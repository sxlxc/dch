module
public import DCH.Unified.Merger.TwoPhaseEngine.RefineLoop
public import DCH.Unified.Merger.TwoPhaseEngine.StackCandidates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion
namespace Second
variable {S T : Finset Point} {K : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S K tab)} {ys : List SiteData} {τ : Params} {b : Bool}

def initialJob (block : HeldSegment S K tab) (z : SiteData) : Refine.Job T S K :=
  let cols := ColumnArray.build (UpperChain T) (upperChain_increasing T)
  ⟨z,.equality block.a,.equality block.b,
    .fresh (tab.interval cols block.a.point block.b.point).handle⟩

def jobs (blocks : List (HeldSegment S K tab)) (ys : List SiteData) :=
  (List.zipWith initialJob blocks ys).reverse

theorem jobs_sites (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    (jobs blocks ys).map Refine.Job.z = ys.reverse ∧ (jobs blocks ys).length = blocks.length := by
  unfold jobs
  rw [List.map_reverse,List.length_reverse]
  induction models with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih =>
    rw [List.zipWith_cons_cons,List.map_cons,List.reverse_cons,List.length_cons,List.length_cons]
    rw [List.reverse_cons,ih.1,ih.2];exact ⟨rfl,rfl⟩

theorem job_rows {block : HeldSegment S K tab} {z : SiteData}
    (model : CandidateModels b τ block z) (width : block.a.point.1 ≤ block.b.point.1) :
    let j := initialJob block z
    SliceRows j.a.point j.d.point j.state.rows ∧
      j.z.inner.map (Loc.eval τ) = j.state.rows.items.map SiteInput.p := by
  have rows := tab.interval_correct _ _ _ width
    (ColumnArray.valid_build (upperChain_increasing T) _) (ColumnArray.valid_build _ _)
  exact ⟨rows,model.2.2.1.trans rows.points.symm⟩

/-- State facts provided by the stack consumer, before the first pop. -/
structure Built (b : Bool) (τ : Params) (base : Heap) (zs : List SiteData)
    (blocks : List (HeldSegment S K tab)) (t : State) (ys : List SiteData) : Prop where
  head : t.reg (port 0) = front (ys.reverse.map SiteData.addr)
  clear : saved t (arg 3) = .nil
  zero : saved t (arg 9) = .nil
  retained : ∃ g, Retained base .nil g (saved t (cell 31)) zs.reverse ∧ Pushed (!b) g .nil t.heap ys
  flags : ∀ z ∈ ys.reverse, ReverseTree (!b) t.heap z ∧ saved t (arg 1) = z.flags ∧
    saved t (arg 4) = {z with closed := false}.flags
  worklist : Worklist t.heap ys.reverse
  models : blocks.Forall₂ (CandidateModels (!b) τ) ys
  clean : ∀ z ∈ zs.reverse, Clean t.heap z
  domain : ∀ i, i ∈ t.heap ↔ i ∈ base ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys

end Second

end DCH.Unified.Merger.TwoPhaseEngine
