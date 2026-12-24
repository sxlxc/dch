module

public import DCH.Merger.ProtectedCharge
public import DCH.Merger.Boundary
public import DCH.Merger.GapCut
import Mathlib.Tactic

/-! # The old bridge over a hidden locally outside vertex

A strict vertex of one input strictly outside the other closure either
appears on the union hull or lies strictly between the two endpoints of
an edge owned by opposite inputs. This identifies the old bridge whose
bypass must cover an unchanged outside input.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

theorem hidden_outside_bridge {A B : Finset Point} {p : Point} (hp : p ∈ upperVertices A)
    (outside : p ∉ upperClosure B) (hidden : p ∉ upperVertices (A ∪ B : Finset Point)) :
    ∃ l r : Point, Adjacent (upperVertices (A ∪ B : Finset Point)) l r ∧ p.1 ∈ Ioo l.1 r.1 ∧
      ((l ∈ A ∧ l ∉ B ∧ r ∈ B ∧ r ∉ A) ∨ (l ∈ B ∧ l ∉ A ∧ r ∈ A ∧ r ∉ B)) := by
  let U := A ∪ B
  have hi : p ∈ U := Finset.mem_union_left _ (upperVertices_subset _ hp)
  have ht := subset_upperClosure U hi
  have absent {q : Point} (hq : q ∈ upperVertices U) : q.1 ≠ p.1 := by
    intro eq
    have top := upperVertex_top hq (eq ▸ ht : (q.1,p.2) ∈ upperClosure U)
    rcases Finset.mem_union.mp (show q ∈ U from upperVertices_subset _ hq) with ha | hb
    · have uq : (p.1,q.2) ∈ upperClosure A := eq ▸ subset_upperClosure A ha
      have same : q = p := Prod.ext eq ((upperVertex_top hp uq).antisymm top)
      exact hidden (same ▸ hq)
    · apply outside
      exact ⟨q.2,top,by rw [←eq]; exact subset_convexHull ℝ _ hb⟩
  let V := vertexFinset U
  obtain ⟨⟨a,ha,ah⟩,⟨b,hb,bh⟩⟩ := (Overlay.closure_iff_roof.mp ht).1
  have va := mem_upperChain.mp ha
  have vb := mem_upperChain.mp hb
  have lower : (V.filter (fun x => x.1 < p.1)).Nonempty := ⟨a,Finset.mem_filter.mpr
    ⟨mem_vertexFinset.mpr va,lt_of_le_of_ne ah (absent va)⟩⟩
  have upper : (V.filter (fun x => p.1 < x.1)).Nonempty := ⟨b,Finset.mem_filter.mpr
    ⟨mem_vertexFinset.mpr vb,lt_of_le_of_ne bh (Ne.symm (absent vb))⟩⟩
  obtain ⟨l,hl,lmax⟩ := (V.filter _).exists_max_image Prod.fst lower
  obtain ⟨r,hr,rmin⟩ := (V.filter _).exists_min_image Prod.fst upper
  obtain ⟨vl,lp⟩ := Finset.mem_filter.mp hl
  obtain ⟨vr,pr⟩ := Finset.mem_filter.mp hr
  have adj : Adjacent (upperVertices U) l r := by
    refine ⟨mem_vertexFinset.mp vl,mem_vertexFinset.mp vr,lp.trans pr,?_⟩
    intro q hq lq
    rcases lt_or_gt_of_ne (absent hq) with before | after
    · exact (lq.not_ge (lmax _ (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hq,before⟩))).elim
    · exact rmin _ (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hq,after⟩)
  have top := upperEdge_support adj _ ht
  have noA (la : l ∈ A) (ra : r ∈ A) : False :=
    (upperVertex_strictly_above_chord hp (subset_upperClosure _ la) (subset_upperClosure _ ra) lp pr).not_ge top
  have noB (lb : l ∈ B) (rb : r ∈ B) : False :=
    outside (below_chord_mem lb rb adj.2.2.1 ⟨lp.le,pr.le⟩ top)
  have lU : l ∈ U := upperVertices_subset _ adj.1
  have rU : r ∈ U := upperVertices_subset _ adj.2.1
  refine ⟨l,r,adj,⟨lp,pr⟩,?_⟩
  rcases Finset.mem_union.mp lU with la | lb
  · have rb := (Finset.mem_union.mp rU).resolve_left (noA la)
    exact .inl ⟨la,fun lb => noB lb rb,rb,noA la⟩
  · have ra := (Finset.mem_union.mp rU).resolve_right (noB lb)
    exact .inr ⟨lb,fun la => noA la ra,ra,noB lb⟩

end DCH.Merger
