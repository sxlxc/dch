module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PlanCost
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open PerturbCmp Overlay Historical ArchiveWindow Set

variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {side : Bool} {τ : Params} {ys : List SiteData} {bs : List (SiteBand S T H)}

/-- Neither contact can occur at an inner vertex. Thus counting the
closed physical slice gives the open column count used by StoredSecond. -/
theorem candidate_length {block : HeldSegment S D tab} {z : SiteData}
    (model : CandidateModels side τ block z) :
    z.inner.length = openColumns (UpperChain T) block.a.point.1 block.b.point.1 := by
  have points := congrArg List.length model.2.2.1
  rw [List.length_map] at points
  rw [points,openColumns,List.countP_eq_length_filter,closedPart]
  congr 1
  apply List.filter_congr
  intro p m
  have left := block.a.no_vertex (mem_upperChain.mp m)
  have right := block.b.no_vertex (mem_upperChain.mp m)
  apply decide_eq_decide.mpr
  exact ⟨fun h => ⟨lt_of_le_of_ne h.1 left.symm,lt_of_le_of_ne h.2 right⟩,
    fun h => ⟨h.1.le,h.2.le⟩⟩

def reverseSize (T : Finset Point) (bs : List (SiteBand S T H)) :=
  (bs.map (SiteBand.reverseColumns (UpperChain T))).sum

theorem candidates_volume (op : Opposite (K:=D) tab bs)
    (models : op.blocks.Forall₂ (CandidateModels side τ) ys) :
    (ys.map (fun y => y.inner.length)).sum = reverseSize T bs := by
  induction op generalizing ys with
  | done => cases models;rfl
  | forward _ _ _ ih =>
    simpa [reverseSize,SiteBand.reverseColumns] using ih models
  | reverse e r a b left right _ tail ih =>
    cases models with
    | cons model models =>
      have len := candidate_length model
      change _ = openColumns (UpperChain T) a.point.1 b.point.1 at len
      rw [left,right] at len
      rw [List.map_cons,List.sum_cons,len,ih models]
      rfl

theorem candidate_charge (op : Opposite (K:=D) tab bs)
    (models : op.blocks.Forall₂ (CandidateModels side τ) ys) :
    capacity ys = 2 * reverseSize T bs + 3 * op.blocks.length ∧
    buildCost ys = (treeRate + 17) * (op.blocks.length + reverseSize T bs) +
      58 * op.blocks.length := by
  rw [← candidates_volume op models,models.length_eq]
  clear models
  induction ys with
  | nil => simp [capacity,buildCost]
  | cons z ys ih =>
    have cap : capacity (z::ys) = 2*z.inner.length+3+capacity ys := rfl
    have work : buildCost (z::ys) = (treeRate+17)*(1+z.inner.length)+58+buildCost ys := rfl
    rw [cap,work,ih.1,ih.2,List.map_cons,List.sum_cons,List.length_cons]
    constructor <;> ring

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
