module
public import DCH.Unified.Merger.TwoPhaseEngine.ZoneAdvance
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

open ColumnRay Zone
variable {S T V : Finset Point} {H : Finset Shortcut} {t : State}

theorem station_bit {z : SiteEnd S V H}
    (sign : Inversion t z.point T) (span : InnerSpan (UpperChain T) z.point.1)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (a : Updated T (discretize T H) H z) :
    a.current.inversions = (if bankRegs t 14 = .nil then 1 else 0) := by
  obtain ⟨⟨u,m,l⟩,v,n,r⟩ := span
  have full : Spans (UpperChain T) z.point.1 := ⟨⟨u,m,l.le⟩,v,n,r.le⟩
  have cls := (clipped_classification cuts (endpoint_inner z)).1
  rw [←discretize_exact,closure_iff_roof,closure_iff_roof,and_iff_right full] at cls
  have eq := a.point
  cases e : a.current with
  | fixed y =>
    rw [e] at eq
    have hit := endpoint_mem y
    change y.point = z.point at eq
    rw [eq] at hit
    have no := mt sign.1.mp (cls.mp (closure_iff_roof.mp hit)).not_gt
    simp [InitialEnd.inversions,no]
  | inverted y _ gt =>
    rw [e] at eq
    change y = z.point at eq
    subst y
    have yes := sign.1.mpr (lt_of_not_ge fun le => gt.not_ge (cls.mpr le).2)
    simp [InitialEnd.inversions,yes]

/-- The caller supplies the query caches, the two splice caches and a
tree on the original patch. Both kinds of station use the same branch.
The signs hold uniformly across all heaps and all witnesses at a level. -/
theorem station_runs (scan : StageSource r I J K G b flip p xs f)
    (wall : Bool) (q : Exact.Query) :
    ∀ᶠ τ in levels, ∀ (a : Slab τ scan) (t : State) (h o : Heap) (phi : ℕ)
      (z : SiteEnd ((painted τ J G).side (!b)).toFinset
        ((painted τ I K).side b).toFinset (scan.x.family τ b)),
      Zone.Loaded t h q scan.lo scan.hi → Padded t scan.patch.rows phi o →
      Split t.heap o h → Direct.Live scan.data h b →
      (if wall then q.c.eval τ = z.point else Exact.Intersection q τ z.point) →
      z.point.1 ∈ Set.Icc a.w.faces.p.point.1 a.w.faces.q.point.1 →
      let U := ((painted τ J G).side b).toFinset
      let F := scan.x.family τ b
      ∃ y k peak, (advance wall).Runs t y k peak ∧ Hardware.Audited (advance wall) t y k peak ∧
        Inversion y z.point U ∧
        (∀ a : Updated U (discretize U F) F z,
          a.current.inversions = (if bankRegs y 14 = .nil then 1 else 0)) ∧
        (Outside scan.lo scan.hi τ z.point → y.heap = t.heap ∧
          Padded y scan.patch.rows phi o ∧ bankRegs y 14 ≠ .nil ∧ k ≤ fee wall + 3 ∧ peak = t.size) ∧
        (¬ Outside scan.lo scan.hi τ z.point → ∃ v : ColumnRay.Window, ∃ g p,
          v.all = scan.patch.rows ∧ Exact.Bracket τ v z.point ∧ Split y.heap g h ∧
          Padded y v.right p g ∧ peak = splitPeak v h ∧ k + reserve v.right.length p ≤
            reserve scan.patch.rows.length phi + fee wall + Exact.roofFee wall +
              C_col_free*(1+v.left.length)+19) := by
  filter_upwards [Exact.slice_signs wall q scan.patch.rows,
    Exact.slice_signs wall q [scan.lo,scan.hi]] with τ patch ext
  intro a t h o phi z load tree sp live geo rng U F
  have off (w : Outside scan.lo scan.hi τ z.point) : z.point ∈ upperClosure U := by
    have m := (wing_zero a.fr.edit a.fr.left a.fr.right z w).1
    rw [discretize_exact] at m
    exact (mem_clippedRegion.mp m).1
  have inside (w : ¬ Outside scan.lo scan.hi τ z.point) : Exact.Spans scan.patch.rows τ z.point :=
    a.patch_span ⟨lt_of_not_ge fun le => w (.inl le),lt_of_not_ge fun le => w (.inr le)⟩
  obtain ⟨y,k,peak,go,audit,inv,out⟩ := advance_runs load tree sp geo
    (ext.1 _ (by simp)) (ext.1 _ (by simp)) off inside live scan.patch.contiguous
    (a.chains b).order patch
  refine ⟨_,_,_,go,audit,inv,station_bit inv (a.fr.domain _ rng).2
    (fun k m => (a.fr.cuts k m).shrink Set.Subset.rfl a.fr.shrink),?_,?_⟩
  · intro wing
    obtain ⟨_,hp,keep,rest⟩ := out.resolve_right fun h => h.1 wing
    exact ⟨hp,keep _ tree,rest⟩
  exact fun mid => (out.resolve_left fun h => mid h.1).2

end DCH.Unified.Merger.TwoPhaseEngine
