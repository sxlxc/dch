module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanSpace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open DCH.Merger Overlay Set
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {a b x y : ℝ}
  {e f : EdgeEquality S T H} {W : EdgeWindows S (discretize T H)}

def Inversion (S T : Finset Point) (a b : ℝ) :=
  ∀ z ∈ Ioo a b, roof (UpperChain T) z < roof (UpperChain S) z

/-- The two roofs are affine near a transverse crossing. They cannot
have the same strict order on both sides of that crossing. -/
theorem separate_inversions (opp : Contact.Opposite S T T)
    (height : e.point.2 = roof (UpperChain T) e.point.1)
    (span : InnerSpan (UpperChain T) e.point.1)
    (lo : a < e.point.1) (hi : e.point.1 < b)
    (left : Inversion S T a e.point.1) (right : Inversion S T e.point.1 b) : False := by
  obtain ⟨⟨l,ml,ll⟩,r,mr,rr⟩ := span
  obtain ⟨u,v,edge,_,_,low,high⟩ := exists_adjacent_transition
    (mem_upperChain.mp ml) (mem_upperChain.mp mr) (ll.trans rr)
    (fun z => z.1 ≤ e.point.1) (fun z => e.point.1 < z.1) ll.le rr.not_ge
    (fun _ _ _ => le_or_gt _ _)
  have lt := lt_of_le_of_ne low (opp.miss e height _ edge.1)
  obtain ⟨p,hp,pe⟩ := exists_between (max_lt lo (max_lt lt e.column.1))
  obtain ⟨q,eq,hq⟩ := exists_between (lt_min hi (lt_min high e.column.2))
  simp only [max_lt_iff] at hp
  simp only [lt_min_iff] at hq
  have one := left p ⟨hp.1,pe⟩
  have two := right q ⟨eq,hq.1⟩
  have meet := height.symm.trans e.height
  rw [edge_roof edge ⟨hp.2.1.le,(pe.trans high).le⟩,
    edge_roof e.edge ⟨hp.2.2.le,(pe.trans e.column.2).le⟩] at one
  rw [edge_roof edge ⟨(lt.trans eq).le,hq.2.1.le⟩,
    edge_roof e.edge ⟨(e.column.1.trans eq).le,hq.2.2.le⟩] at two
  rw [edge_roof edge ⟨low,high.le⟩,edge_roof e.edge ⟨e.column.1.le,e.column.2.le⟩] at meet
  have id : (e.point.1-p) * (edgeHeight u v q - edgeHeight e.l e.r q) =
      (q-e.point.1) * (edgeHeight e.l e.r p - edgeHeight u v p) +
      (q-p) * (edgeHeight u v e.point.1 - edgeHeight e.l e.r e.point.1) := by
    unfold edgeHeight
    ring
  rw [meet,sub_self,mul_zero,add_zero] at id
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr pe) (sub_neg.mpr two)).not_ge
    (id.symm ▸ (mul_pos (sub_pos.mpr eq) (sub_pos.mpr one)).le)

def Flanks (j : Job S T H) :=
  (j.a.point ∈ upperVertices S ∨ ∃ z < j.a.point.1, Inversion S T z j.a.point.1) ∧
  (j.d.point ∈ upperVertices S ∨ ∃ z > j.d.point.1, Inversion S T j.d.point.1 z)

theorem Flanks.split {j : Job S T H} (ends : Flanks j)
    (opp : Contact.Opposite S T T) (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (hit : Discovered W j.a.point.1 x j.d.point.1 e f) :
    j.a.Ordered (.equality e) ∧ (SiteEnd.equality f).Ordered j.d ∧
    Inversion S T e.point.1 f.point.1 := by
  have width := hit.left.2.trans hit.right.1
  have inv : Inversion S T e.point.1 f.point.1 := fun z m =>
    Contact.raw_polarity cuts model ⟨hit.left.1.trans m.1.le,m.2.le.trans hit.right.2⟩
      (hit.polarity _ m)
  refine ⟨⟨lt_of_le_of_ne hit.left.1 ?_,by cases j.a <;> trivial⟩,
    ⟨lt_of_le_of_ne hit.right.2 ?_,by cases j.d <;> trivial⟩,inv⟩
  · intro eq
    have m : e.point.1 ∈ Icc j.a.point.1 j.d.point.1 := ⟨hit.left.1,width.le.trans hit.right.2⟩
    rcases ends.1 with v|⟨z,lt,left⟩
    · exact e.no_vertex v eq
    rw [eq] at lt left
    exact separate_inversions opp (Contact.raw_height cuts model e m)
      ((discretize_innerSpan _).mp (model.outerSpan _ m)) lt width left inv
  intro eq
  have m : f.point.1 ∈ Icc j.a.point.1 j.d.point.1 := ⟨hit.left.1.trans width.le,hit.right.2⟩
  rcases ends.2 with v|⟨z,lt,right⟩
  · exact f.no_vertex v eq.symm
  rw [←eq] at lt right
  exact separate_inversions opp (Contact.raw_height cuts model f m)
    ((discretize_innerSpan _).mp (model.outerSpan _ m)) width lt inv right

end DCH.Unified.Merger.TwoPhaseEngine.Refine
