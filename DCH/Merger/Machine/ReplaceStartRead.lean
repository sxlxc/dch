module

public import DCH.Merger.Machine.GuardEntryRead
public import DCH.Merger.Machine.ReplaceBalancedCall

/-! From a saved clipped finger to the inputs for a complete phase call.
The buffer is collected at the two guards selected by the machine. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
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
local notation "clip_" => ClipEntry post v G ms labels finger
local notation "owns_" => ApplyShortcuts.Rep S V G ms
local notation "oldLabels_" => List.Forall₂ (NamesAt (cells d A B)) (UpperChain (discretize V G)) labels

def entryWork (b : Buffer) (len : ℕ) := 231+b.materialize+len

/-- The phase account reserves 231 units. Add the balance up to 795
for both station walks including slot access and register writes.
The original finger implementation also fits this budget. -/
def startWork (b : Buffer) (len clip : ℕ) := entryWork b len+564+clip

structure StartRead (post : SplicePost was t I d p L root l r A B es xs slots)
    (whole : Sites table a b) (nameAt : Old→ℕ)
    {finger : Reestablish.Cursor (UpperChain (discretize V G)) post.view.old.1} (clip : ClipEntry post v G ms labels finger)
    (mode : Option Stations.Guide) (k : Mem) (u w : Old) (arr : ColumnArray (UpperChain U)) : Prop where
  executes : post.GuardRun mode k
  heap : k.heap=t.heap
  first : k.reg 60=.ptr (nameAt u)
  last : k.reg 61=.ptr (nameAt w)
  array : let b := clip.clip.cursor.collect u.point.1 w.point.1
          ∃(ord : b.points.Pairwise fun x y => x.1<y.1),arr.keys.size=b.middle.length ∧
            (∀x∈Set.Icc u.point.1 w.point.1,arr.Valid x) ∧
            (∀x∈Set.Icc u.point.1 w.point.1,(b.store ord).vertical x=arr.vertical x)

variable {mode : Option Stations.Guide}
local notation "threads_" => GuardInput (I:=I) (d:=d) was root l r A B es whole nameAt leftAnchor rightAnchor mode
local notation "stored_" => SlabIndex (I:=I) (d:=d) whole rv
local notation "bracketed_" => Bracketed post whole nameAt leftAnchor rightAnchor
variable {clip : ClipEntry post v G ms labels finger}
  {k : Mem} {part : whole.Local c e}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
local notation "box_" => Cursor.collect (ApplyShortcuts.LabelPass.cursor (ClipEntry.clip clip))
  (Prod.fst (SiteEnd.point c)) (Prod.fst (SiteEnd.point e))
local notation "entry_" => entryWork box_ L.length

theorem ClipEntry.start (clip : clip_) (legal : LegalReplace I d p L)
    (rep : owns_) (threads : threads_) (index : stored_) (br : bracketed_)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (back : ColumnArray (UpperChain T)) (nextTab : CandidateTable T) (csp : ℕ) (large : 125≤csp) :
    ∃(m : Mem) (u w : Old) (slice : whole.Local u w) (array : ColumnArray (UpperChain U)) (limit : ℕ),
      let b := clip.clip.cursor.collect u.point.1 w.point.1
      StartRead post whole nameAt clip mode m u w array ∧
      Nonempty (FringeInput slice rv post.view leftAnchor rightAnchor T) ∧
      slice.Complete post.view rv array (post.valid.packetArray back) nextTab leftAnchor rightAnchor csp limit ∧
      entryWork b L.length+limit≤whole.energy+rv.energy+7*(∑z∈S,(phase S V whole.selected z).credit csp)+
        (∑z∈V,(phase V S (rv.selections.image PointCertificate.origin) z).credit csp)+phaseFee csp L.length := by
  obtain ⟨oldGP,oldDis⟩ := input_geometry I d gp ex
  obtain ⟨newGP,newDis⟩ := input_geometry (J) d gp' ex'
  rw [fixedSide] at newGP newDis
  have cuts (g) (mem : g∈G) := (rep.localCut g mem).shrink (Set.Subset.rfl : upperClosure S⊆_) legal.shrinking
  have model := RoofSite.on_domains newGP newDis cuts br.domain
  have markedStreaks := whole.reverse_marks rv index.crossings
  cases mode with
  | none =>
    obtain ⟨threads⟩ := threads
    obtain ⟨m,u,w,slice,call,heap,first,last,_,array,ord,limit,size,valid,vertical,fringe,complete,cost⟩ :=
      prepare_complete post legal whole nameAt threads.rows threads.side threads.away threads.off br.left br.right
        br.slot rep.localCut br.bracket whole.apart index.forward oldGP oldDis newGP newDis clip.clip.owners
        clip.clip.correct rep.separate br.domain clip.clip.cursor back nextTab csp large index.reverseCuts rv
        index.reverse (whole.reverse_apart rv) markedStreaks index.accounted model
    refine ⟨m,u,w,slice,array,limit,⟨call,heap,first,last,ord,size,valid,vertical⟩,fringe,complete,?_⟩
    dsimp only [entryWork,Buffer.materialize,phaseFee]
    omega
  | some guide =>
    change GuideReady (I:=I) (d:=d) guide whole nameAt (cells d A B) leftAnchor rightAnchor at threads
    obtain ⟨m,i,j,⟨part⟩,call,heap,first,last,hp,hq⟩ := threads.choose br legal rep.localCut oldGP oldDis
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
    have finish := repair.complete_archive h (by omega) model
    refine ⟨m,i,j,part,arr,_,⟨call,heap,first,last,sort,size,valid,vertical⟩,⟨h⟩,finish,?_⟩
    rw [post.fresh] at cost ⊢
    dsimp only [entryWork,Buffer.materialize,phaseFee]
    rw [Nat.add_mul,Nat.add_mul]
    omega

end DCH.Merger.Physical.PaperReplace
