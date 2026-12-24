module

public import DCH.Hull.ChartIndexedStore
import Mathlib.Tactic

/-! The concrete two-round query representation starts on the all-null
machine. The public existence theorem follows from the remaining edit
program alone by the existing eight-chart and public dispatch reductions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex
open PointerMachine IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic
open scoped Classical

variable {K : ℕ} {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}

theorem Layer.empty {H D} {hp : Parametric.Heap H D}
    (X : Index hp) (j : ℕ) (e : IntervalTree.Sentinels.Symbolic.Mutable H) (tag : Point → ℕ)
    (rt : RecordKeys.Root.named tag e.tree.root=.empty) :
    Layer X j e tag ∅ .nil := by
  unfold Layer
  rw [rt]
  refine ⟨id,fun _ => ∅,rfl,?_⟩
  intro i hi
  simp [visits,RecordKeys.VerticalPathMachine.rootPath,ContactQueryMachine.rootVisits] at hi

theorem optimal_empty (hs : Merger.Spec ops rep φ C) (root : Fin K) :
    Indexed (optimal hs) root ∅ ⟨fun _ => .nil,∅⟩ := by
  have empty : Arena.project (F:=4) ∅ = ∅ := by
    apply Finmap.ext_lookup;intro i;simp
  refine ⟨_,0,(OptimalHull.heap hs).empty_rep,Nat.zero_le _,?_,?_⟩
  · change Closed (Arena.project ∅) .nil
    rw [empty]
    exact Closed.empty
  dsimp only
  rw [empty]
  apply Layer.empty
  rfl

/-- Sufficient remaining implementation obligation for the original public
target. No query, initialization of query data, or dispatch routine is an
input. Both update routines must pay for their actual framed executions. -/
theorem of_edits (hs : Merger.Spec ops rep φ C) {root : Fin K} {edit I c}
    (h : Edits (optimal hs) root edit I c) : HullProgram.ExistsWithBounds :=
  SingleChart.realizes (spec h (optimal_empty hs root))

theorem chart_store (hs : Merger.Spec ops rep φ C) {root : Fin K} {edit I c}
    (h : Edits (optimal hs) root edit I c) :
    ∃ (R F : ℕ) (P : ChartStore R F) (J : Rep R F) (A : ℕ), P.Spec J A :=
  ⟨_,_,_,_,_,SingleChart.chartStore_spec (spec h (optimal_empty hs root))⟩

end DCH.Primal.Physical.ChartIndex
