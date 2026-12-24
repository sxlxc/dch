module

public import DCH.Merger.BridgeCrossing
import Mathlib.Tactic

/-! # The unique mixed union edge above a transverse crossing

At an ordinary crossing the entering edge of one chain and the leaving
edge of the other form an upward turn. Their chord gives a point of the
union closure strictly above both finite roofs at the crossing column.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

/-- If the union is strictly above both finite roofs at a column, there
is a unique mixed union edge whose open projection contains that column. -/
theorem bridge_over_roofs {A B : Finset Point} {x y : ℝ}
    (atA : ∀ z, (x,z) ∈ upperClosure A → z ≤ y) (atB : ∀ z, (x,z) ∈ upperClosure B → z ≤ y)
    (high : ∃ z > y, (x,z) ∈ upperClosure (A ∪ B : Finset Point)) :
    ∃! h : Point × Point, Adjacent (upperVertices (A ∪ B : Finset Point)) h.1 h.2 ∧
      x ∈ Ioo h.1.1 h.2.1 ∧
      ((h.1 ∈ A ∧ h.1 ∉ B ∧ h.2 ∈ B ∧ h.2 ∉ A) ∨ (h.1 ∈ B ∧ h.1 ∉ A ∧ h.2 ∈ A ∧ h.2 ∉ B)) := by
  let U := A ∪ B
  obtain ⟨z,zy,zm⟩ := high
  obtain ⟨dom,top⟩ := closure_iff_roof.mp zm
  let u : Point := (x,roof (UpperChain U) x)
  have above : y < u.2 := zy.trans_le top
  have no (S : Finset Point) (hs : ∀ v, (x,v) ∈ upperClosure S → v ≤ y) : u ∉ upperClosure S :=
    fun h => above.not_ge (hs _ h)
  have noInput : u ∉ U := by
    intro hu
    rcases Finset.mem_union.mp hu with a|b
    · exact no _ atA (subset_upperClosure _ a)
    · exact no _ atB (subset_upperClosure _ b)
  obtain ⟨e,hm,inc⟩ := (graph_roof (upperChain_increasing U) u).mpr ⟨dom,rfl⟩
  obtain ⟨lmem,flat|adj⟩ := edge_shape (upperChain_increasing U) hm
  · have col := inc.1
    rw [←flat] at col
    have eq := Edge.at_left inc (col.2.antisymm col.1)
    exact (noInput (eq ▸ upperVertices_subset _ (mem_upperChain.mp lmem))).elim
  have edge : Adjacent (upperVertices U) e.l e.r := by
    simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using adj
  have lm : e.l ∈ U := upperVertices_subset _ edge.1
  have rm : e.r ∈ U := upperVertices_subset _ edge.2.1
  have openx : x ∈ Ioo e.l.1 e.r.1 := by
    refine ⟨lt_of_le_of_ne inc.1.1 (fun eq => noInput (Edge.at_left inc eq.symm ▸ lm)),?_⟩
    apply lt_of_le_of_ne inc.1.2
    intro eq
    have h₂ := inc.2
    rw [show u.1=e.r.1 from eq] at h₂
    have endEq := (Edge.on_right (e := e) (Or.inl edge.2.2.1)).2
    exact noInput ((Prod.ext eq (h₂.trans endEq.symm) : u=e.r) ▸ rm)
  have noA (hl : e.l ∈ A) (hr : e.r ∈ A) : False :=
    no _ atA (below_chord_mem hl hr edge.2.2.1 inc.1 inc.2.le)
  have noB (hl : e.l ∈ B) (hr : e.r ∈ B) : False :=
    no _ atB (below_chord_mem hl hr edge.2.2.1 inc.1 inc.2.le)
  refine ⟨(e.l,e.r),⟨edge,openx,?_⟩,?_⟩
  · rcases Finset.mem_union.mp lm with la | lb
    · have rb := (Finset.mem_union.mp rm).resolve_left (noA la)
      exact .inl ⟨la,fun lb => noB lb rb,rb,noA la⟩
    · have ra := (Finset.mem_union.mp rm).resolve_right (noB lb)
      exact .inr ⟨lb,fun la => noA la ra,ra,noB lb⟩
  · rintro ⟨a,b⟩ ⟨other,hx,_⟩
    by_contra diff
    rcases edges_ordered upperVertex_x_injective other edge diff with before | after
    · exact hx.2.not_ge (before.trans openx.1.le)
    · exact openx.2.not_ge (after.trans hx.1.le)

private theorem upward_chord {l e r : Point} (before : l.1 < e.1) (after : e.1 < r.1)
    (turn : edgeSlope l e < edgeSlope e r) : e.2 < edgeHeight l r e.1 := by
  unfold edgeSlope at turn
  rw [div_lt_div_iff₀ (sub_pos.mpr before) (sub_pos.mpr after)] at turn
  unfold edgeHeight edgeSlope
  rw [←sub_lt_iff_lt_add',div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr (before.trans after))]
  linarith

private theorem slope_left_part {a b e : Point} (inside : a.1 < e.1)
    (height : e.2 = edgeHeight a b e.1) : edgeSlope a e = edgeSlope a b := by
  change (e.2-a.2)/(e.1-a.1) = _
  rw [div_eq_iff (sub_pos.mpr inside).ne',height]
  unfold edgeHeight
  ring

private theorem slope_right_part {a b e : Point} (inside : e.1 < b.1) (ord : a.1 < b.1)
    (height : e.2 = edgeHeight a b e.1) : edgeSlope e b = edgeSlope a b := by
  unfold edgeSlope
  rw [div_eq_iff (sub_pos.mpr inside).ne',height]
  unfold edgeHeight edgeSlope
  field_simp [(sub_pos.mpr ord).ne']
  ring

/-- A proper crossing in the interiors of two nonparallel finite input
edges determines its unique mixed union edge. -/
theorem transverse_crossing_bridge {A B : Finset Point} {a b c d e : Point}
    (ab : Adjacent (upperVertices A) a b) (cd : Adjacent (upperVertices B) c d)
    (xa : e.1 ∈ Ioo a.1 b.1) (xb : e.1 ∈ Ioo c.1 d.1)
    (ya : e.2 = edgeHeight a b e.1) (yb : e.2 = edgeHeight c d e.1)
    (transverse : edgeSlope a b ≠ edgeSlope c d) :
    ∃! h : Point × Point, Adjacent (upperVertices (A ∪ B : Finset Point)) h.1 h.2 ∧
      e.1 ∈ Ioo h.1.1 h.2.1 ∧
      ((h.1 ∈ A ∧ h.1 ∉ B ∧ h.2 ∈ B ∧ h.2 ∉ A) ∨ (h.1 ∈ B ∧ h.1 ∉ A ∧ h.2 ∈ A ∧ h.2 ∉ B)) := by
  apply bridge_over_roofs (fun y hy => (upperEdge_support ab _ hy).trans_eq ya.symm)
    (fun y hy => (upperEdge_support cd _ hy).trans_eq yb.symm)
  rcases lt_or_gt_of_ne transverse with h | h
  · have turn : edgeSlope a e < edgeSlope e d := by
      rwa [slope_left_part xa.1 ya,slope_right_part xb.2 cd.2.2.1 yb]
    exact ⟨_,upward_chord xa.1 xb.2 turn,below_chord_mem (Finset.mem_union_left _ (upperVertices_subset _ ab.1))
      (Finset.mem_union_right _ (upperVertices_subset _ cd.2.1)) (xa.1.trans xb.2) ⟨xa.1.le,xb.2.le⟩ le_rfl⟩
  · have turn : edgeSlope c e < edgeSlope e b := by
      rwa [slope_left_part xb.1 yb,slope_right_part xa.2 ab.2.2.1 ya]
    exact ⟨_,upward_chord xb.1 xa.2 turn,below_chord_mem (Finset.mem_union_right _ (upperVertices_subset _ cd.1))
      (Finset.mem_union_left _ (upperVertices_subset _ ab.2.1)) (xb.1.trans xa.2) ⟨xb.1.le,xa.2.le⟩ le_rfl⟩

end DCH.Merger
