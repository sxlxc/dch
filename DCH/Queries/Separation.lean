module

public import DCH.Queries.Frames
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! Existence of bounding rays from an exterior point and of a supporting
line at a boundary point. The separation arguments are used only to prove
completeness of the finite query algorithm. -/

@[expose] public section
noncomputable section
namespace DCH.Primal
open Set

private theorem linear_dot (f : Point →ₗ[ℝ] ℝ) (p : Point) :
    f p = dot (f (1,0),f (0,1)) p := by
  have eq : p = p.1 • ((1,0) : Point) + p.2 • ((0,1) : Point) := by ext <;> simp
  calc
    f p = f (p.1 • ((1,0) : Point) + p.2 • ((0,1) : Point)) := congrArg f eq
    _ = _ := by rw [map_add,map_smul,map_smul]; change p.1 * f (1,0) + p.2 * f (0,1) = _; dsimp [dot]; ring

private theorem linear_dot_nonzero {f : Point →ₗ[ℝ] ℝ} (h : f ≠ 0) :
    ((f (1,0),f (0,1)) : Point) ≠ 0 := by
  intro eq
  apply h
  apply LinearMap.ext
  intro p
  rw [linear_dot f p,eq]
  simp [dot]

theorem strict_separation {S : Finset Point} {q : Point} (h : q ∉ convexHull ℝ (S : Set Point)) :
    ∃ d, ∀ p ∈ S, dot d q < dot d p := by
  obtain ⟨f,v,hq,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (S.finite_toSet.isClosed_convexHull ℝ) h
  refine ⟨(f (1,0),f (0,1)),fun p hp => ?_⟩
  exact (linear_dot f.toLinearMap q).symm.trans_lt ((hq.trans (hf p (subset_convexHull ℝ _ hp))).trans_eq (linear_dot f.toLinearMap p))

theorem boundary_support {K : Set Point} {q : Point} (cv : Convex ℝ K) (hq : q ∈ K)
    (outside : q ∉ interior K) : ∃ d : Point, d ≠ 0 ∧ ∀ p ∈ K, dot d p ≤ dot d q := by
  by_cases hi : (interior K).Nonempty
  · obtain ⟨f,ne,bound⟩ := geometric_hahn_banach_of_nonempty_interior_point cv outside hi
    refine ⟨_,linear_dot_nonzero (f := f.toLinearMap) (fun eq => ne (ContinuousLinearMap.ext (fun p => DFunLike.congr_fun eq p))),?_⟩
    intro p hp
    exact (linear_dot f.toLinearMap p).symm.le.trans ((bound p hp).trans_eq (linear_dot f.toLinearMap q))
  · let U := affineSpan ℝ K
    have qm : q ∈ U := subset_affineSpan ℝ K hq
    have proper : U.direction < ⊤ := lt_top_iff_ne_top.mpr fun eq =>
      hi (cv.interior_nonempty_iff_affineSpan_eq_top.mpr
        ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨q,qm⟩).mp eq))
    obtain ⟨f,ne,kernel⟩ := U.direction.exists_le_ker_of_lt_top proper
    refine ⟨_,linear_dot_nonzero ne,fun p hp => ?_⟩
    have hz : f (p-q) = 0 := kernel (U.vsub_mem_direction (subset_affineSpan ℝ K hp) qm)
    rw [map_sub,sub_eq_zero] at hz
    simpa only [← linear_dot f] using hz.le

def displacement (d q p : Point) := dot d p - dot d q
def perpendicular (d : Point) : Point := (-d.2,d.1)

private theorem polar_turn (d q a z : Point) :
    displacement d q a * displacement (perpendicular d) q z -
      displacement (perpendicular d) q a * displacement d q z = (d.1^2+d.2^2)*turn q a z := by
  dsimp [displacement,dot,perpendicular,turn]
  ring

private theorem normal_pos {d : Point} (ne : d ≠ 0) : 0 < d.1^2+d.2^2 := by
  by_cases h : d.1 = 0
  · have hy : d.2 ≠ 0 := fun e => ne (Prod.ext h e)
    nlinarith [sq_pos_of_ne_zero hy,sq_nonneg d.1]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg d.2]

/-- Choose the two angular extremes in an open half-plane by ordering
the transverse coordinate divided by the positive separating coordinate. -/
theorem exterior_ray {S : Finset Point} (nonempty : S.Nonempty) {q : Point}
    (outside : q ∉ convexHull ℝ (S : Set Point)) (c : Bool) :
    ∃ a ∈ S, q ≠ a ∧ OnSide S q a c := by
  obtain ⟨d,sep⟩ := strict_separation outside
  have nd : d ≠ 0 := by
    rintro rfl
    obtain ⟨p,hp⟩ := nonempty
    simpa [dot] using sep p hp
  let slope := fun p => displacement (perpendicular d) q p / displacement d q p
  have pos {p} (hp : p ∈ S) : 0 < displacement d q p := sub_pos.mpr (sep p hp)
  have angle {a z} (ha : a ∈ S) (hz : z ∈ S) : slope a ≤ slope z ↔ 0 ≤ turn q a z := by
    change _ / _ ≤ _ / _ ↔ _
    rw [div_le_div_iff₀ (pos ha) (pos hz)]
    have eq := polar_turn d q a z
    constructor
    · intro h
      apply nonneg_of_mul_nonneg_right (a := d.1^2+d.2^2) _ (normal_pos nd)
      linarith
    · intro h
      have b := mul_nonneg (normal_pos nd).le h
      linarith
  have different {a : Point} (ha : a ∈ S) : q ≠ a := fun eq => outside (eq ▸ subset_convexHull ℝ _ ha)
  cases c with
  | true =>
    obtain ⟨a,ha,le⟩ := S.exists_min_image slope nonempty
    exact ⟨a,ha,different ha,fun z hz => (angle ha hz).mp (le z hz)⟩
  | false =>
    obtain ⟨a,ha,le⟩ := S.exists_max_image slope nonempty
    refine ⟨a,ha,different ha,fun z hz => ?_⟩
    have h := (angle hz ha).mp (le z hz)
    dsimp [turn] at h ⊢
    linarith

/-- When a supporting normal is known and a second input lies on its
line, one of the orientations of the ray supports the entire hull. -/
theorem ray_of_normal {S : Finset Point} {d q a : Point} (nd : d ≠ 0) (tie : dot d a = dot d q)
    (bound : ∀ z ∈ S, dot d z ≤ dot d q) : ∃ c, OnSide S q a c := by
  have sign (z : Point) : (d.1^2+d.2^2)*turn q a z =
      displacement (perpendicular d) q a * (dot d q-dot d z) := by
    rw [← polar_turn]
    simp [displacement,tie]
    ring
  by_cases h : 0 ≤ displacement (perpendicular d) q a
  · refine ⟨true,fun z hz => ?_⟩
    have le := mul_nonneg h (sub_nonneg.mpr (bound z hz))
    rw [← sign] at le
    exact nonneg_of_mul_nonneg_right le (normal_pos nd)
  · refine ⟨false,fun z hz => ?_⟩
    have le := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sub_nonneg.mpr (bound z hz))
    rw [← sign] at le
    exact nonpos_of_mul_nonpos_right le (normal_pos nd)

/-- At a boundary query representable using other inputs, a nonzero
supporting ray reaches one of those inputs, also for a collinear hull. -/
theorem boundary_ray {S : Finset Point} {q : Point}
    (inside : q ∈ convexHull ℝ (↑(S.erase q) : Set Point))
    (bd : q ∉ interior (convexHull ℝ (S : Set Point))) :
    ∃ a ∈ S, q ≠ a ∧ ∃ c, OnSide S q a c := by
  have sub : (↑(S.erase q) : Set Point) ⊆ (S : Set Point) := Finset.erase_subset ..
  obtain ⟨d,nd,bound⟩ := boundary_support (convex_convexHull ℝ _) (convexHull_mono sub inside) bd
  have bounds (p) (hp : p ∈ S) := bound p (subset_convexHull ℝ _ hp)
  have slice := hull_support_slice (↑(S.erase q) : Set Point) d (dot d q) (fun p hp => bounds p (sub hp))
  have inSlice : q ∈ convexHull ℝ ((↑(S.erase q) : Set Point) ∩ {p | dot d p = dot d q}) :=
    slice ▸ (show q ∈ convexHull ℝ (↑(S.erase q) : Set Point) ∩ {p | dot d p = dot d q} from ⟨inside,rfl⟩)
  have hn : ((↑(S.erase q) : Set Point) ∩ {p | dot d p = dot d q}).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e] at inSlice
    simp at inSlice
  obtain ⟨a,ha,tie⟩ := hn
  obtain ⟨ne,hS⟩ := Finset.mem_erase.mp ha
  exact ⟨a,hS,ne.symm,ray_of_normal nd tie bounds⟩

end DCH.Primal
