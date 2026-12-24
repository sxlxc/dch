module

public import DCH.Merger.Machine.ReplaceDeltaCommit
public import DCH.Merger.Machine.ReplaceMarkerWrite
import Mathlib.Tactic

/-! Both guards at the remote end of an expanded interval survive. Remove the common last crossing from both operands of the finite event difference. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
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
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}


variable {start : ℕ} {priorRows : List SiteRow} {selected : Point→ℕ} {owners : Point→OwnerPair} {faces : Point→EndRow}
variable {tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch} {h : Storage}
local notation "traced_" => RecordTrace.Valid tr post v start priorRows selected owners faces room dir addr h
local notation "trOwners" => publishedPairs I owners (RecordTrace.items tr)
local notation "trFaces" => WindowPlan.nextFaces (RecordTrace.plan tr)
local notation "trPublic" => publicEvent trOwners
local notation "trGuards" => guardOf d selected trOwners


open ReversePatch
open Cslib.Algorithms.Lean

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {g : Links.Store} {ids : Spine.Markers}
  {view : SpliceView} {lo hi : Point}
local notation "inner_" => EqualityIndex.interior patch.window.live
local notation "replies_" => List.map (fun q => Binding.out (RecordTrace.items tr q)) inner_
local notation "inputs_" => List.map (fun q => shells (RecordTrace.edges tr q)) inner_

variable {route outer : Router} {src : SourceStream} {image : Point → Proposal}
  {res : CallResult (StreamState d)}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {work : ℕ}
local notation "guard_" => guardOf d selected owners
local notation "faces_" => endPort guard_ (publicEvent owners) faces
local notation "ref_" edges_:max => sourceRef guard_ (publicEvent owners) faces edges_
  (Prod.fst (SiteEnd.point (ArchivePatch.low patch))) (Prod.fst (SiteEnd.point (ArchivePatch.high patch)))
local notation "original" edges_:max st:max => packetStream (ref_ edges_) (PhaseStream.margins st) (PhaseStream.raw st)

variable {route outer : Router} {src : SourceStream} {image : Point → Proposal}
  {res : CallResult (StreamState d)}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {work : ℕ}
local notation "guard_" => guardOf d selected owners
local notation "faces_" => endPort guard_ (publicEvent owners) faces
local notation "ref_" edges_:max => sourceRef guard_ (publicEvent owners) faces edges_
  (Prod.fst (SiteEnd.point (ArchivePatch.low patch))) (Prod.fst (SiteEnd.point (ArchivePatch.high patch)))
local notation "original" edges_:max st:max => packetStream (ref_ edges_) (PhaseStream.margins st) (PhaseStream.raw st)


local notation "prev_" => Sites.Local.live (Expanded.localPart (ArchivePatch.old patch))
local notation "removed_" => EqualityIndex.interior prev_

namespace Difference
theorem disjoint_suffix {us tail : List Point}
    (ord : (us++tail).Pairwise fun a b => a.1<b.1) {z : Tagged}
    (m : z∈(us.map finiteTag).toFinset) : z∉(tail.map finiteTag).toFinset := by
  intro clash
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  obtain ⟨y,b,e⟩ := List.mem_map.mp (List.mem_toFinset.mp clash)
  have eq : y=x := congrArg Tagged.point e
  subst y
  exact (lt_irrefl _ ((List.pairwise_append.mp ord).2.2 x a x b))

theorem cancel_suffix {us vs tail : List Point}
    (ord : (us++tail).Pairwise fun a b => a.1<b.1) :
    ((us++tail).map finiteTag).toFinset \ ((vs++tail).map finiteTag).toFinset=
      (us.map finiteTag).toFinset \ (vs.map finiteTag).toFinset := by
  ext z
  simp only [List.map_append,List.toFinset_append,Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun p => ⟨p.1.resolve_right (fun n => p.2 (.inr n)),fun n => p.2 (.inl n)⟩,
    fun p => ⟨.inl p.1,fun n => n.elim p.2 (disjoint_suffix ord p.1)⟩⟩

end Difference

theorem WindowGeometry.inside_delta (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (phase : PhaseStream patch arr work)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points)
    (gp' : GeneralPosition (J).points) (ex : exclusive I) (ex' : exclusive (J)) :
    let us := ((removed_).map finiteTag).toFinset
    let vs := ((inner_).map finiteTag).toFinset
    us\vs=finiteTags I\finiteTags (J) ∧ vs\us=finiteTags (J)\finiteTags I := by
  have width : patch.old.low.point.1<patch.old.high.point.1 := by
    rw [←patch.lowColumn,←patch.highColumn];exact phase.span
  obtain ⟨left,right⟩ := patch_tags ok legal gp gp' ex ex' x.edit x.low x.high patch x.sameLow
    x.sameHigh x.width x.lo x.hi x.cutsOld x.cuts x.dom
  have old_ := right_order (prev_)
  have new_ := right_order patch.window.live
  rw [interior_append _ width,←patch.highOwner] at left right old_
  rw [interior_append _ phase.span] at left right new_
  rw [Difference.cancel_suffix old_] at left
  rw [Difference.cancel_suffix new_] at right
  exact ⟨left,right⟩

end DCH.Merger.Physical.PaperReplace
