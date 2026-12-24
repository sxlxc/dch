module

public import DCH.Merger.TieHorizontal
import Mathlib.Tactic

/-! At a repeated column the lower point stays hidden. If the two copies move apart, one of the two outer neighbors witnesses a strictly negative turn. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

namespace Horizontal
variable {h : Horizontal U u v} {sub : B⊆U} {m : a∈B}

theorem nonneg (h : Horizontal U u v) (sub : B⊆U) (m : a∈B)
    (shown : shift u v a∈upperVertices (B.image (shift u v)))
    (ml : l∈B) (mr : r∈B) (left : (shift u v l).1<(shift u v a).1)
    (right : (shift u v a).1<(shift u v r).1) : 0≤margin (up u l) (up u a) (up u r) := by
  have slope := upperVertex_slopes shown (Finset.mem_image_of_mem _ ml) (Finset.mem_image_of_mem _ mr)
    left right
  exact le_of_not_gt fun neg =>
    ((slope_iff_margin left right).mp slope).not_gt (h.fall _ (sub ml) _ (sub m) _ (sub mr) neg)

theorem highest (h : Horizontal U u v) (sub : B⊆U) (both : Bracketed B) (m : a∈B)
    (shown : shift u v a∈upperVertices (B.image (shift u v))) (mb : b∈B)
    (eq : b.x=a.x) (higher : Better a b) : False := by
  have above := h.rise.above _ (sub m) _ (sub mb) higher
  have hx : (up u b).1=(up u a).1 := eq
  rcases lt_trichotomy (shift u v b).1 (shift u v a).1 with lt|same|gt
  · have side : b.side≠a.side := by
      intro e
      simp only [shift,eq,e,lt_self_iff_false] at lt
    obtain ⟨r,mr,rt⟩ := (both _ m _ mb eq side).2
    have neg : margin (up u b) (up u a) (up u r)<0 := by
      rw [margin,hx,sub_self,mul_zero,sub_zero]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr above) (sub_pos.mpr rt)
    exact (h.nonneg sub m shown mb mr lt (h.order _ (sub m) _ (sub mr) rt)).not_gt neg
  · have ne : shift u v b≠shift u v a :=
      fun e => above.ne' (show (shift u v b).2=(shift u v a).2 from congrArg Prod.snd e)
    have below := upperVertex_column shown (Finset.mem_image_of_mem (shift u v) mb) same ne
    exact above.not_gt below
  · have side : b.side≠a.side := by
      intro e
      simp only [shift,eq,e,lt_self_iff_false] at gt
    obtain ⟨l,ml,lt⟩ := (both _ m _ mb eq side).1
    have neg : margin (up u l) (up u a) (up u b)<0 := by
      rw [margin,hx,sub_self,mul_zero,zero_sub]
      exact neg_lt_zero.mpr (mul_pos (sub_pos.mpr above) (sub_pos.mpr lt))
    exact (h.nonneg sub m shown ml mb (h.order _ (sub ml) _ (sub m) lt) gt).not_gt neg

theorem reveal (h : Horizontal U u v) (sub : B⊆U) (both : Bracketed B) (m : a∈B) :
    shift u v a∈upperVertices (B.image (shift u v)) ↔ Exposed B a := by
  refine ⟨fun shown => ?_,h.shows _ sub _ m⟩
  have top := fun b mb eq => h.highest sub both m shown (b:=b) mb eq
  refine ⟨upperVertex_iff_slopes.mpr ⟨Finset.mem_image_of_mem _ m,?_,?_⟩,?_⟩
  · intro p mp eq ne
    obtain ⟨b,mb,rfl⟩ := Finset.mem_image.mp mp
    exact lt_of_le_of_ne (le_of_not_gt fun lt => top b mb eq (.inl lt)) (fun y => ne (Prod.ext eq y))
  · intro p mp q mq left right
    obtain ⟨l,ml,rfl⟩ := Finset.mem_image.mp mp
    obtain ⟨r,mr,rfl⟩ := Finset.mem_image.mp mq
    have atZero := h.nonneg sub m shown ml mr (h.order _ (sub ml) _ (sub m) left)
      (h.order _ (sub m) _ (sub mr) right)
    exact (slope_iff_margin left right).mpr (lt_of_not_ge (fun le =>
      atZero.not_gt (h.rise.negative _ (sub ml) _ (sub m) _ (sub mr) left right le)))
  · intro b mb same
    exact le_of_not_gt fun lt => top b mb (congrArg Prod.fst same) (.inr ⟨same.symm,lt⟩)

end Horizontal

end DCH.Merger.Tie
