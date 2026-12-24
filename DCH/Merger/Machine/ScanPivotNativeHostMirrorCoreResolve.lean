module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGather
import Mathlib.Tactic

/-! Resolve both endpoints of each extent and all direct marks in three linear passes. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Plan
variable {a₀ : Plan manager d} {v₁ : MarkedVertex} {g₁ : CutGuard} {k₁ : Shortcut}
local notation "cuts_" => (a₀.model.G)
local notation "board_" => (a₀.proof.slab)
local notation "path_" => (UpperChain (discretize initial_ cuts_))
local notation "side_" => (manager.source)
local notation "foot_" => (footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
  (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ side_))

variable {id : Map} {edges : Incidents} {atlas : Atlas I (relocated φ manager.source)}
local notation "pub_" => (locate (book φ side_))
local notation "atRoom_" => (fun p => roomsAt φ side_ p true)

def requests (a : Plan manager d) (right : Bool) :=
  a.proof.slab.ranges.map (fun g => facePoint g.cut (if right then g.hi else g.lo))

def direct (a : Plan manager d) :=
  (a.proof.slab.marks.filter (fun v => v.owner.isNone)).map MarkedVertex.p

def seek (a : Plan manager d) (id : Map) (ps : List Point) :=
  gather (sourced (id ∘ Label.sample) (UpperChain (discretize initial_ a.model.G))) ps

theorem seek_ends (a : Plan manager d) (id : Map) (right : Bool) :
    (a.seek id (a.requests right)).1=(a.requests right).map (id ∘ Label.sample) ∧
    (a.seek id (a.requests right)).2≤6*(UpperChain (discretize initial_ a.model.G)).length+1 := by
  apply gather_ok _ (upperChain_increasing _)
  · unfold Increasing requests
    rw [List.pairwise_map]
    apply a.valid.rep.marks.extents.order.imp
    intro g g' lt
    cases right
    · exact g.width.trans_lt lt
    exact lt.trans_le g'.width
  intro p mem
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp mem
  cases right
  · exact (endpoints m).1
  exact (endpoints m).2

theorem seek_direct (a : Plan manager d) (id : Map) :
    (a.seek id a.direct).1=a.direct.map (id ∘ Label.sample) ∧
    (a.seek id a.direct).2≤6*(UpperChain (discretize initial_ a.model.G)).length+1 := by
  apply gather_ok _ (upperChain_increasing _)
  · have all : Increasing (a.proof.slab.marks.map MarkedVertex.p) := by
      rw [a.valid.rep.marks.geometry.points]
      exact upperChain_increasing _
    exact all.sublist ((List.filter_sublist ..).map _)
  intro p mem
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨here,none⟩ := List.mem_filter.mp m
  exact unmarked here (Option.isNone_iff_eq_none.mp none)

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
