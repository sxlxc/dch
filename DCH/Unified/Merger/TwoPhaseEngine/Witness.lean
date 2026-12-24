module
public import DCH.Unified.Merger.TwoPhaseEngine.Reachable
public import DCH.Unified.Merger.TwoPhaseEngine.Pass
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

theorem guard_keys (scan : deleted D r u p f s) :
    scan.patch.rows.map key = [0,0] := by
  have all : ∀ z ∈ scan.patch.rows, key z = 0 := by
    intro z m
    apply empty_lane_key (scan.scan.paths true).1
    rw [scan.patch.contiguous]
    simp [m]
  rw [List.map_congr_left all,List.map_const',scan.patch.length]
  rfl

/-- The same input has a genuine semantic pass, an equality away from
all stationary vertices and a failed raw tree specification. -/
theorem singleton_obstruction (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s,
      scan.patch.rows.map key = [0,0] ∧
      (∀ initial m, ¬ Built initial scan.patch.rows m) ∧
      ∀ᶠ τ in levels, ∃ e : EngineInput τ (ofScan scan),
        (scan.patch.rows.map (Loc.eval τ)).Pairwise (fun a b => a.1 < b.1) ∧
        scan.patch.rows.map (fun z => z.point.pt) ≠ e.view.patch ∧
        Nonempty (e.toSlab.window.Plan 125) ∧
        ∃ lo hi, SiteBand.reversed (.equality lo) (.equality hi) ∈ e.w.faces.part.live.bands ∧
          ∀ z ∈ scan.data.lane false, (z.eval τ).1 ≠ lo.point.1 := by
  obtain ⟨D,r,u,f,s,scan,ready,no⟩ := reachable_no_build p
  refine ⟨D,r,u,f,s,scan,guard_keys scan,no,?_⟩
  filter_upwards [ready,padding_alternates (single_delete p) (tail:=[]) rfl] with τ input alt
  obtain ⟨e,_⟩ := input
  obtain ⟨plan,_⟩ := e.toSlab.plan
  obtain ⟨g,z,edge,gate,top,mem,arc⟩ := alt.witness
  obtain ⟨_,_,lo,hi,band,_⟩ :=
    forced (A:=painted τ (single p) ∅) e.fr rfl rfl e.old edge gate top mem arc
  exact ⟨e,by rw [e.patch];exact e.fr.edit.patch_sorted,no_raw_view scan e.toSlab,⟨plan⟩,
    lo,hi,band,equality_not_locator (e.chains false) lo⟩

end DCH.Unified.Merger.TwoPhaseEngine
