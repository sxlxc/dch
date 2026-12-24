module

public import DCH.Merger.Machine.ReplaceDirectChoice
import Mathlib.Tactic

/-! Execute the old guard search on the interleaved certificate, with the two lost equalities read at the retiring vertex. No incidence register or virtual slot word is an input to the execution. -/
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

theorem SplicePost.Selected.direct (chosen : picked_) (br : region_) (fr : fringe_)
    (legal : LegalReplace I d p L) (access : access_) (live : Spine.Resident g whole rv)
    (anch : Spine.Anchored whole rv pins) (cached : Spine.Cached d g cache whole rv)
    (ready : Exchange.Ready whole rv) : direct_ := by
  obtain ⟨tr,lp,rp,ml,mr⟩ := br.triple access.points access.regions
  obtain ⟨_,idx⟩ := access.range
  obtain ⟨lowWord,highWord,low,high,hit⟩ := chosen.match_
  have indexed := cached.stored
  have faces := cached.paired.faces_ ready
  have shown := post.pivot_visible legal
  have le := fr.edit.old_left_link fr.left
  have ge := fr.edit.old_right_link fr.right
  have span := span_between (endpoint_inner a) (endpoint_inner b)
    ⟨fr.low.1.trans le.2.2.1.le,ge.2.2.1.le.trans fr.high.2⟩
  have diff : post.view.old∉S :=
    fun m => Finset.disjoint_left.mp fr.oldDis m (upperVertices_subset _ ge.1)
  obtain ⟨inside,above⟩ := exposed_above fr.edit fr.left fr.right shown diff span fr.cuts
  have geo : Exchange.Geometry S V G K := ⟨fr.oldGP,fr.oldDis,fr.cuts,fr.rev⟩
  have first := indexed.lookup (right:=false) live geo faces le fr.low inside above fr.first low
  have last := indexed.lookup (right:=true) live geo faces ge fr.high inside above fr.last high
  rw [post.old] at first last

  have pinned := anch.front.placed.pinned live
  refine ⟨lp,rp,post.retiring.1,post.retiring.2.1,?_⟩
  subst leftAnchor rightAnchor
  have read_ := Spine.read_match live access.valid pinned tr idx access.contact
    (fun z m => (access.regions z m).1) fr shown low high first last hit
  obtain ⟨same,time⟩ := Spine.fromPins_eq (g:=g) (pins:=pins.front) (contacts:=guide.contacts)
    (a₀:=post.rawLeft) (a₁:=post.guards.old) (a₂:=post.rawRight)
    (left:=cache.regs.moving (p,false)) (right:=cache.regs.moving (p,true))
  refine ⟨same.trans read_,?_⟩
  simp only [SplicePost.guardsAt,TimeM.time_bind,TimeM.time_tick]
  omega

end DCH.Merger.Physical.PaperReplace
