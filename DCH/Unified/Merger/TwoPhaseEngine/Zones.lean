module
public import DCH.Unified.Merger.TwoPhaseEngine.LaneCoverage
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
  {scan : StageSource r I J K G b flip p xs f}

open ColumnRay Set
variable {S V T : Finset Point} {H : Finset Shortcut} {v : SpliceView} {l r' : Point}

/-- The conclusion applies to every witness in the historical pass, including
both kinds of old station and both endpoints of the patch. -/
theorem wing_zero (edit : v.Valid V T) (west : v.leftEnd = some l)
    (east : v.rightEnd = some r') (z : SiteEnd S V H)
    (off : z.point.1 ≤ l.1 ∨ r'.1 ≤ z.point.1) :
    z.point ∈ upperClosure (discretize T H) ∧
    ∀ a : Updated T (discretize T H) H z, a.current.inversions = 0 := by
  have mem := endpoint_mem z
  rw [discretize_exact] at mem
  have now := (edit.guard_fiber west east off).mp mem
  rw [←discretize_exact] at now
  refine ⟨now,fun a => ?_⟩
  have le := (closure_iff_roof.mp now).2
  rw [←a.point] at le
  cases eq : a.current with
  | fixed => rfl
  | inverted _ _ gt => rw [eq] at le;exact (gt.not_ge le).elim

theorem Slab.patch_span (a : Slab τ scan) {z : Point}
    (mid : z.1 ∈ Ioo (scan.lo.eval τ).1 (scan.hi.eval τ).1) :
    Exact.Spans scan.patch.rows τ z := by
  have ends : scan.lo.eval τ ∈ scan.patch.rows.map (Loc.eval τ) ∧
      scan.hi.eval τ ∈ scan.patch.rows.map (Loc.eval τ) := by
    rw [a.patch,SpliceView.patch,a.fr.left,a.fr.right]
    simp
  obtain ⟨u,m,e⟩ := List.mem_map.mp ends.1
  obtain ⟨w,n,d⟩ := List.mem_map.mp ends.2
  exact ⟨⟨u,m,by rw [e];exact mid.1.le⟩,w,n,by rw [d];exact mid.2⟩

/-- No patch coverage condition is needed for any of the archived cuts. -/
theorem Slab.zones (a : Slab τ scan)
    (z : SiteEnd ((painted τ J G).side (!b)).toFinset
      ((painted τ I K).side b).toFinset (scan.x.family τ b)) :
    let T := ((painted τ J G).side b).toFinset
    let H := scan.x.family τ b
    ((z.point.1 ≤ (scan.lo.eval τ).1 ∨ (scan.hi.eval τ).1 ≤ z.point.1) ∧
      ∀ y : Updated T (discretize T H) H z, y.current.inversions = 0) ∨
    (z.point.1 ∈ Ioo (scan.lo.eval τ).1 (scan.hi.eval τ).1 ∧
      ∃ w : ColumnRay.Window, w.all = scan.patch.rows ∧ Exact.Bracket τ w z.point) := by
  by_cases off : z.point.1 ≤ (scan.lo.eval τ).1 ∨ (scan.hi.eval τ).1 ≤ z.point.1
  · exact .inl ⟨off,(wing_zero a.fr.edit a.fr.left a.fr.right z off).2⟩
  push Not at off
  have ord := upperChain_increasing ((painted τ J G).side b).toFinset
  rw [←(a.chains b).order,List.pairwise_map,scan.patch.contiguous] at ord
  exact .inr ⟨off,Exact.bracket_exists
    (List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.1 (a.patch_span off)⟩

end DCH.Unified.Merger.TwoPhaseEngine
