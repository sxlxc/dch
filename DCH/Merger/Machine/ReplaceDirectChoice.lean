module

public import DCH.Merger.Machine.ReplaceDirectRegion
import Mathlib.Tactic

/-! Geometric witnesses for the two guard choices. These hypotheses refer only to the old certificate and source triple. -/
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

structure SplicePost.Selected (post : SplicePost was t I d p L root l r A B es xs slots)
    (whole : Sites table a b) (nameAt : Old → ℕ) (guide : Stations.Guide)
    (lo hi : Point) (i j : Old) : Prop where
  first : Choice false whole.certs whole.equalities lo.1 post.view.old.1 i
  last : Choice true whole.certs whole.equalities hi.1 post.view.old.1 j
  match_ : ∃low high,Slot false whole nameAt lo.1 low ∧ Slot true whole nameAt hi.1 high ∧
    (guide.read post.rawLeft post.guards.old post.rawRight low high).ret=(.ptr (nameAt i),.ptr (nameAt j))

theorem SplicePost.pivot_visible (post : SplicePost was t I d p L root l r A B es xs slots)
    (legal : LegalReplace I d p L) : post.view.old∈upperVertices (S∪V : Finset Point) := by
  simpa only [Finset.union_comm (I.side (!d)).toFinset (I.side d).toFinset,side_union,post.old]
    using mem_upperChain.mp legal.exposed

theorem SplicePost.Region.choose (br : region_) (access : access_) (legal : LegalReplace I d p L)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V))
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) :
    ∃(i j : Old),Nonempty (whole.Local i j) ∧ post.Selected whole nameAt guide leftAnchor rightAnchor i j := by
  obtain ⟨tr,_,_,ml,mr⟩ := br.triple access.points access.regions
  obtain ⟨rs,idx⟩ := access.range
  have member := (post.valid.before.inputs post.view.old).mp (by simp [SpliceView.oldList])
  have different : post.view.old∉S := fun h => Finset.disjoint_left.mp dis h member
  obtain ⟨low,first⟩ := witness_slot false leftAnchor.1 whole nameAt
  obtain ⟨high,last⟩ := witness_slot true rightAnchor.1 whole nameAt
  subst leftAnchor rightAnchor
  obtain ⟨i,j,mem,first_,last_,hit⟩ := access.valid.select tr idx access.contact cuts
    (fun z m => (access.regions z m).1) post.valid br.left br.right (post.pivot_visible legal) different br.bracket gp dis first last
  exact ⟨i,j,mem,first_,last_,low,high,first,last,hit⟩

end DCH.Merger.Physical.PaperReplace
