module
public import DCH.Unified.Merger.TwoPhaseEngine.Windows
public import DCH.Unified.Merger.TwoPhaseEngine.Boundary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open ColumnRay

/-- Necessary even if each call is allowed to start again from any part
of the original patch and is given the query and all four caches for free. -/
def PatchComparisons (a : Slab τ (ofScan scan)) :=
  ∀ x ∈ a.w.faces.part.live.cuts, ∃ (v : ColumnRay.Window) (z : Point),
    v.all ⊆ scan.patch.rows ∧ z.1 = x ∧ Exact.Bracket τ v z

theorem comparisons_span (a : Slab τ (ofScan scan)) (h : PatchComparisons a)
    (pt : Point) (hit : pt.1 ∈ a.w.faces.part.live.cuts) :
    Exact.Spans scan.patch.rows τ pt := by
  obtain ⟨v,z,sub,eq,br⟩ := h pt.1 hit
  refine ⟨⟨v.l,sub (by simp [ColumnRay.Window.all,ColumnRay.Window.left]),?_⟩,
    v.r,sub (by simp [ColumnRay.Window.all,ColumnRay.Window.right]),?_⟩
  · rw [←eq];exact br.left
  rw [←eq];exact br.right

/-- A real semantic plan, and hardware build and cleanup on the same
unified input. The last comparison of the plan cannot be bracketed. -/
theorem singleton_plan_domain (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s, ∀ᶠ τ in levels,
      ∃ e : UnifiedInput τ scan, Nonempty (e.toSlab.window.Plan 125) ∧
        TaggedBuild.Built (TaggedBuild.start e.state scan.patch.rows scan.patch.post)
          scan.patch.rows ∧
        (∃ t k, TaggedBuild.lifetime.Runs
          (TaggedBuild.start e.state scan.patch.rows scan.patch.post) t k
          (e.state.size+C_col_space*3) ∧ t.heap = e.state.heap) ∧
        ¬ PatchComparisons e.toSlab := by
  obtain ⟨D,r,u,f,s,scan,info⟩ := singleton_patch_run p
  refine ⟨D,r,u,f,s,scan,?_⟩
  filter_upwards [info] with τ witness
  obtain ⟨e,_,hit,no,built,t,k,run,_,hp,_⟩ := witness
  obtain ⟨plan,_⟩ := e.toSlab.plan
  exact ⟨e,⟨plan⟩,built,⟨t,k,run,hp⟩,fun h =>
    no _ (List.Subset.refl _) (comparisons_span e.toSlab h _ hit)⟩

theorem no_patch_only_sweep (p : Point) :
    ¬ ∀ D r u f s, ∀ scan : deleted D r u p f s, ∀ᶠ τ in levels,
      ∀ e : UnifiedInput τ scan, PatchComparisons e.toSlab := by
  intro all
  obtain ⟨D,r,u,f,s,scan,info⟩ := singleton_plan_domain p
  obtain ⟨_,⟨e,_,_,_,no⟩,yes⟩ := (info.and (all D r u f s scan)).exists
  exact no (yes e)

end DCH.Unified.Merger.TwoPhaseEngine
