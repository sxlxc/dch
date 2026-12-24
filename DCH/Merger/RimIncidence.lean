module

public import DCH.Merger.RimCover
import Mathlib.Tactic

/-! Finite forbidden lines for a new endpoint. Duality represents
intersections by the same pair construction as joins. The forbidden
family also covers incidences with old line intersections. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

theorem switch (h : OnLine a p) : OnLine p a := by
  unfold OnLine dual at *
  linarith

theorem unique (hp : OnLine a p) (hq : OnLine a q) (hp' : OnLine b p) (hq' : OnLine b q)
    (ne : p≠q) : a=b := by
  unfold OnLine dual at *
  have diff : p.1≠q.1 := by
    intro h
    apply ne
    rw [h] at hp
    exact Prod.ext h (hp.symm.trans hq)
  have zero : (a.1-b.1)*(p.1-q.1)=0 := by linarith
  have same := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr diff))
  rw [same] at hp
  exact Prod.ext same (by linarith)

def joins (S : Finset Point) := (S ×ˢ S).image (fun g => joinLine g.1 g.2)

theorem generated (hp : p∈S) (hq : q∈S) (ne : p≠q)
    (ha : OnLine a p) (hb : OnLine a q) : a∈joins S := by
  have col : p.1≠q.1 := fun eq => ne (Prod.ext eq (by
    unfold OnLine at *
    rw [eq] at ha
    exact ha.symm.trans hb))
  have eq := unique ha hb (onLine_join_left p q) (onLine_join_right col) ne
  exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,eq.symm⟩

def obstacles (S : Finset Point) := joins (S∪joins (joins S))

def Avoids (S : Finset Point) (p : Point) :=
  ∀a∈obstacles S,¬OnLine a p

theorem old (sub : S⊆R) (h : PairLine S a) : a∈joins R := by
  obtain ⟨p,mp,q,mq,ne,hp,hq⟩ := h
  exact generated (sub mp) (sub mq) ne hp hq

theorem Avoids.pair (avoid : Avoids R p) (sub : S⊆R) (m : PairLine S a) : ¬OnLine a p :=
  avoid _ (old (sub.trans Finset.subset_union_left) m)

theorem Avoids.concurrence (avoid : Avoids R p) (sub : S⊆R) (pair : PairLine S a) (other : PairLine S b)
    (ne : a≠b) (mp : OnLine c p) (mq : q∈S) (hit : OnLine c q)
    (ha : OnLine a z) (hb : OnLine b z) (hc : OnLine c z) : z∈S := by
  by_contra no
  have meet := generated (old sub pair) (old sub other) ne (switch ha) (switch hb)
  exact avoid c (generated (Finset.mem_union_left _ (sub mq)) (Finset.mem_union_right _ meet)
    (fun eq => no (eq ▸ mq)) hit hc) mp

end Rim

end DCH.Merger
