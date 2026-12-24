module

public import DCH.Merger.Machine.ReplaceDirectRead
public import DCH.Merger.Machine.ScanRetainedBudget
import Mathlib.Tactic

/-! Direct guard selection and cursor materialization at entry to the two phase repair. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open ReversePatch Cslib.Algorithms.Lean
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b}
  {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands}
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G
variable {ms : List MarkedVertex} {labels : List EdgeNames}
  {finger : Reestablish.Cursor (UpperChain (discretize (I.side d).toFinset G)) post.view.old.1}
  {nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)}
  {leftAnchor rightAnchor : Point} {csp : ℕ}

variable {guide : Stations.Guide} {g : Links.Store} {ll rr : Links.Ref} {k : Mem}
  {part : whole.Local c e} {clip : ClipEntry post v G ms labels finger}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}



open Stations ClipAccess
variable {cache : Spine.Cache} {pins : Spine.PinTables}
local notation "access_" => GuideReady (I:=I) (d:=d) guide whole nameAt (cells d A B) leftAnchor rightAnchor
local notation "region_" => SplicePost.Region post a b leftAnchor rightAnchor

local notation "picked_" => SplicePost.Selected post whole nameAt guide leftAnchor rightAnchor c e
local notation "fringe_" => FringeInput part rv post.view leftAnchor rightAnchor T
local notation "direct_" => SplicePost.DirectRead post g (Spine.address b.point c) (Spine.address b.point e) (Spine.PinTables.front pins)
  (Stations.Guide.contacts guide) (Spine.Cache.regs cache)

local notation "clip_" => ClipEntry post v G ms labels finger
local notation "owns_" => ApplyShortcuts.Rep S V G ms
local notation "stored_" => SlabIndex (I:=I) (d:=d) whole rv
local notation "box_" => Cursor.collect (ApplyShortcuts.LabelPass.cursor (ClipEntry.clip clip))
  (Prod.fst (SiteEnd.point c)) (Prod.fst (SiteEnd.point e))
local notation "entry_" => entryWork box_ L.length

def CursorResult (box : Buffer) {W : Finset Point} (arr : ColumnArray (UpperChain W)) (low high : ℝ) :=
  ∃(ord : box.points.Pairwise fun x y => x.1<y.1),arr.keys.size=box.middle.length ∧
    (∀x∈Set.Icc low high,arr.Valid x) ∧
    (∀x∈Set.Icc low high,(box.store ord).vertical x=arr.vertical x)

theorem ClipEntry.begin_direct (clip : clip_) (legal : LegalReplace I d p L)
    (rep : owns_) (access : access_) (index : stored_) (br : region_)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (live : Spine.Resident g whole rv) (anch : Spine.Anchored whole rv pins)
    (cached : Spine.Cached d g cache whole rv) (ready : Exchange.Ready whole rv)
    (back : ColumnArray (UpperChain T)) (nextTab : CandidateTable T) (csp : ℕ) (large : 125≤csp) :
    ∃(u w : Old) (slice : whole.Local u w) (array : ColumnArray (UpperChain U)) (limit : ℕ),
      let box := clip.clip.cursor.collect u.point.1 w.point.1
      post.DirectRead g (Spine.address b.point u) (Spine.address b.point w) pins.front guide.contacts cache.regs ∧
      CursorResult box array u.point.1 w.point.1 ∧
      Nonempty (FringeInput slice rv post.view leftAnchor rightAnchor T) ∧
      slice.Taped post.view rv array (post.valid.packetArray back) nextTab leftAnchor rightAnchor csp limit ∧
      entryWork box L.length+limit≤whole.energy+rv.energy+7*(∑z∈S,(phase S V whole.selected z).credit csp)+
        (∑z∈V,(phase V S (rv.selections.image PointCertificate.origin) z).credit csp)+phaseFee csp L.length := by
  obtain ⟨oldGP,oldDis⟩ := input_geometry I d gp ex
  obtain ⟨newGP,newDis⟩ := input_geometry (J) d gp' ex'
  rw [fixedSide] at newGP newDis
  have cuts (g) (mem : g∈G) := (rep.localCut g mem).shrink (Set.Subset.rfl : upperClosure S⊆_) legal.shrinking
  have model := RoofSite.on_domains newGP newDis cuts br.domain
  have markedStreaks := whole.reverse_marks rv index.crossings
  obtain ⟨i,j,⟨part⟩,chosen⟩ := br.choose access legal rep.localCut oldGP oldDis
  have hp := chosen.first
  have hq := chosen.last
  obtain ⟨arr,sort,limit,size,valid,vertical,repair,cost⟩ :=
    part.aligned_run post.valid br.left br.right hp hq oldGP oldDis newGP newDis rep.localCut legal.shrinking
      clip.clip.owners clip.clip.correct rep.separate whole.apart index.forward br.domain clip.clip.cursor
      back nextTab csp large index.reverseCuts (fields rv.selections rv.crossings) rv.selections
      index.reverse (whole.reverse_apart rv) markedStreaks index.accounted
  have lo := (owner_before false a).trans br.bracket.1
  have hi := br.bracket.2.trans (neg_le_neg_iff.mp (owner_before true b))
  have order := (post.valid.old_left_link br.left).2.2.1.trans (post.valid.old_right_link br.right).2.2.1
  have dom (x : ℝ) (pos : x∈Set.Icc i.point.1 j.point.1) :=
    br.domain x ⟨part.before.order.trans pos.1,pos.2.trans part.after.order⟩
  let h : FringeInput part rv post.view leftAnchor rightAnchor T :=
    ⟨post.valid,br.left,br.right,⟨lo,order.le.trans hi⟩,⟨lo.trans order.le,hi⟩,hp,hq,oldGP,oldDis,
      newGP,newDis,rep.localCut,index.reverseCuts,legal.shrinking,dom,clip.clip.owners,clip.clip.correct,
      rep.separate,whole.apart,index.forward,whole.reverse_apart rv,index.reverse,markedStreaks,index.accounted⟩
  have finish := repair.save_patch h (by omega) model
  refine ⟨i,j,part,arr,_,chosen.direct br h legal access live anch cached ready,⟨sort,size,valid,vertical⟩,⟨h⟩,finish,?_⟩
  rw [post.fresh] at cost ⊢
  dsimp only [entryWork,Buffer.materialize,phaseFee]
  rw [Nat.add_mul,Nat.add_mul]
  omega


end DCH.Merger.Physical.PaperReplace
