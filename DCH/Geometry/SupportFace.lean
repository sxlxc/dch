module

public import DCH.Queries
public import DCH.Geometry.Columns
public import DCH.Envelope
import Mathlib.Tactic

/-! A supporting face is the convex hull of the attaining inputs. This
identifies the entire contact segment, even if many inputs tie. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

theorem dot_blend (d u v : Point) (a b : ℝ) :
    dot d (a • u + b • v) = a*dot d u + b*dot d v := by
  change d.1*(a*u.1+b*v.1)+d.2*(a*u.2+b*v.2) = _
  unfold dot
  ring

theorem dot_le_on_hull {S : Set Point} {d : Point} {c : ℝ} (h : ∀ p ∈ S, dot d p ≤ c) :
    ∀ p ∈ convexHull ℝ S, dot d p ≤ c := by
  apply convexHull_min h
  intro p hp q hq a b ha hb sum
  change dot d p ≤ c at hp
  change dot d q ≤ c at hq
  change dot d (a • p + b • q) ≤ c
  rw [dot_blend,← one_mul c,← sum,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

/-- Taking an exposed face commutes with taking the convex hull of the
generators. The maximum may have arbitrarily many attaining points. -/
theorem hull_support_slice (S : Set Point) (d : Point) (c : ℝ)
    (bounds : ∀ p ∈ S, dot d p ≤ c) :
    convexHull ℝ S ∩ {p | dot d p = c} = convexHull ℝ (S ∩ {p | dot d p = c}) := by
  let F := convexHull ℝ (S ∩ {p | dot d p = c})
  have allEq (p) (hp : p ∈ F) : dot d p = c := by
    have cv : Convex ℝ {p | dot d p = c} := by
      intro u hu v hv a b _ _ sum
      change dot d (a • u+b • v) = c
      rw [dot_blend,hu,hv,← add_mul,sum,one_mul]
    exact convexHull_min inter_subset_right cv hp
  have cover : S ⊆ {p | dot d p < c ∨ p ∈ F} := by
    intro p hp
    rcases lt_or_eq_of_le (bounds p hp) with h | h
    · exact Or.inl h
    · exact Or.inr (subset_convexHull ℝ _ ⟨hp,h⟩)
  have cv : Convex ℝ {p | dot d p < c ∨ p ∈ F} := by
    intro u hu v hv a b ha hb sum
    rcases ha.eq_or_lt with rfl | ha
    · simp_all
    rcases hb.eq_or_lt with rfl | hb
    · simp_all
    change dot d u < c ∨ u ∈ F at hu
    change dot d v < c ∨ v ∈ F at hv
    change dot d (a • u+b • v) < c ∨ _
    rw [dot_blend]
    have decomp : a*c+b*c=c := by rw [← add_mul,sum,one_mul]
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl ((add_lt_add (mul_lt_mul_of_pos_left hu ha) (mul_lt_mul_of_pos_left hv hb)).trans_eq decomp)
    · exact Or.inl (by rw [allEq _ hv]; linarith [mul_lt_mul_of_pos_left hu ha])
    · exact Or.inl (by rw [allEq _ hu]; linarith [mul_lt_mul_of_pos_left hv hb])
    · exact Or.inr (convex_convexHull ℝ _ hu hv ha.le hb.le sum)
  refine Set.Subset.antisymm ?_ fun p hp => ⟨convexHull_mono inter_subset_left hp,allEq p hp⟩
  rintro p ⟨hp,he⟩
  exact (convexHull_min cover cv hp).resolve_left (show dot d p = c from he).not_lt

/-- Endpoint coordinates give a segment on the supporting line. The
projection g can be either coordinate, provided it separates its points. -/
theorem segment_of_coordinate {l p r : Point} (g : Point → ℝ)
    (blend : ∀ a b : ℝ, g (a • l + b • r) = a*g l + b*g r)
    (le₁ : g l ≤ g p) (le₂ : g p ≤ g r)
    (unique : ∀ q ∈ segment ℝ l r, g q = g p → q = p) : p ∈ segment ℝ l r := by
  by_cases eq : g r = g l
  · exact unique l (left_mem_segment ..) (by linarith) ▸ left_mem_segment ..
  have pos : 0 < g r - g l := sub_pos.mpr (lt_of_le_of_ne (le₁.trans le₂) (Ne.symm eq))
  let a := (g r-g p)/(g r-g l)
  let b := (g p-g l)/(g r-g l)
  have sum : a+b=1 := by dsimp [a,b]; field_simp; ring
  have mem : a • l + b • r ∈ segment ℝ l r :=
    ⟨a,b,div_nonneg (sub_nonneg.mpr le₂) pos.le,div_nonneg (sub_nonneg.mpr le₁) pos.le,sum,rfl⟩
  have coordinate : g (a • l+b • r) = g p := by rw [blend]; dsimp [a,b]; field_simp; ring
  exact unique _ mem coordinate ▸ mem

/-- At a finite support slope, taking the least and greatest abscissas
among the ties recovers the maximal face in the primal hull. -/
theorem upper_face_segment {S : Finset Point} {l r : Point} {t : ℝ} (hl : l ∈ S) (hr : r ∈ S)
    (active : t ∈ Envelope.activity S l) (right : dual r t = dual l t)
    (ends : ∀ p ∈ S, dual p t = dual l t → l.1 ≤ p.1 ∧ p.1 ≤ r.1) :
    convexHull ℝ (S : Set Point) ∩ {p | dual p t = dual l t} = segment ℝ l r := by
  have negDual (p : Point) : dot (-t,1) p = -dual p t := by dsimp [dot,dual]; ring
  have slice := hull_support_slice (S : Set Point) (-t,1) (-dual l t)
    (fun p hp => by rw [negDual]; exact neg_le_neg (active p hp))
  simp only [negDual,neg_inj] at slice
  rw [slice]
  refine (convexHull_min ?_ (convex_segment ..)).antisymm ?_
  · rintro p ⟨hp,he⟩
    obtain ⟨le₁,le₂⟩ := ends p hp he
    apply segment_of_coordinate Prod.fst (fun _ _ => rfl) le₁ le₂
    rintro q ⟨a,b,_,_,sum,rfl⟩ hx
    have ord : dual (a • l+b • r) t = dual l t := by
      have h := dot_blend (-t,1) l r a b
      simp only [negDual,right] at h
      linarith [show a*dual l t+b*dual l t=dual l t by rw [← add_mul,sum,one_mul]]
    refine Prod.ext hx ?_
    change dual p t = dual l t at he
    dsimp only [dual] at ord he
    change (a • l+b • r).1 = p.1 at hx
    rw [hx] at ord
    linarith
  · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨hl,rfl⟩)
      (subset_convexHull ℝ _ ⟨hr,right⟩)

end DCH
