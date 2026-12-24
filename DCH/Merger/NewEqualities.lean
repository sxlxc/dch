module

public import DCH.Merger.SpliceEqualities
public import DCH.Merger.SpliceClipArray
public import DCH.Merger.EventAttribution
import Mathlib.Tactic

/-! New equality points of a public splice are incident to its replacement
window or to a new vertical end. Count them without charging the unchanged
prefix and suffix. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical
variable {S T U : Finset Point} {v : SpliceView}

private theorem same_successor {a b c : Point} (ab : Adjacent (upperVertices U) a b)
    (ac : Adjacent (upperVertices U) a c) : b=c :=
  upperVertex_x_injective ab.2.1 ac.2.1 ((ab.2.2.2 _ ac.2.1 ac.2.2.1).antisymm (ac.2.2.2 _ ab.2.1 ab.2.2.1))

theorem Valid.new_edge_owner (h : v.Valid T U) {a b : Point} (edge : Adjacent (upperVertices U) a b) :
    a ∈ v.patch ∨ Adjacent (upperVertices T) a b := by
  by_cases mem : a ∈ v.patch
  · exact .inl mem
  obtain ⟨N,eq,old,new_⟩ := h.unchanged (upperVertices_subset _ edge.1) mem
  have before := old.next_ok
  have after := new_.next_ok
  cases succ : N.next with
  | none =>
    rw [succ] at after
    exact (edge.2.2.1.not_ge (eq ▸ after b edge.2.1)).elim
  | some c =>
    rw [succ] at before after
    have oldEdge : Adjacent (upperVertices T) a c := eq ▸ before
    have newEdge : Adjacent (upperVertices U) a c := eq ▸ after
    exact .inr (same_successor edge newEdge ▸ oldEdge)

/-- Every new equality of the complete boundaries, including the vertical
end rays. The cardinality is linear in the replacement list. -/
theorem Valid.new_equalities_bound (h : v.Valid T U)
    (gp : GeneralPosition (U ∪ S : Finset Point)) (dis : Disjoint U S) :
    ∃ F : Finset Point, (F : Set Point)=(upperHull U ∩ upperHull S) \ upperHull T ∧
      F.card ≤ 2*v.fresh.length+6 := by
  let X := (upperHull U ∩ upperHull S) \ upperHull T
  have each (a : Point) : ∃ W : Finset Point, W.card ≤ 2 ∧
      ∀ b, Adjacent (upperVertices U) a b → ∀ p ∈ upperHull S, p.2=edgeHeight a b p.1 → p ∈ W := by
    by_cases ex : ∃ b, Adjacent (upperVertices U) a b
    · obtain ⟨b,edge⟩ := ex
      obtain ⟨W,small,hit⟩ := edge_frontier_two gp dis edge
      exact ⟨W,small,fun c ec => same_successor edge ec ▸ hit⟩
    · exact ⟨∅,by simp,fun b e => (ex ⟨b,e⟩).elim⟩
  choose W small hit using each
  let A := v.patch.toFinset.biUnion W
  let ends := endColumns (UpperChain U)
  let B := (ends.map (fun x => (x,roof (UpperChain S) x))).toFinset
  have cover {p : Point} (hx : p ∈ X) : p ∈ A ∪ B := by
    rcases (upperHull_iff_graph_or_ray _).mp hx.1.1 with ⟨e,he,on_⟩ | ray
    · obtain ⟨edge,strict⟩ := proper_edge gp dis he on_ hx.1.2
      rcases h.new_edge_owner edge with own | old
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e.l,List.mem_toFinset.mpr own,hit e.l e.r edge p hx.1.2 on_.2⟩)
      · exact (hx.2 ((upperHull_iff_graph_or_ray _).mpr (.inl (edge_graph old strict on_.2)))).elim
    · obtain ⟨tip,hm,col,_⟩ := (endRay_iff (upperChain_increasing U) p).mp ray
      obtain ⟨x,mx,eq⟩ := List.mem_map.mp hm
      have px : p.1=x := col.trans (congrArg Prod.fst eq.symm)
      have owner : ∃ a ∈ U, a.1=x := by
        by_cases empty : UpperChain U=[]
        · simp [endColumns,empty] at mx
        · simp only [endColumns,empty,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at mx
          rcases mx with rfl | rfl
          · exact ⟨_,upperVertices_subset _ (mem_upperChain.mp (List.head_mem empty)),rfl⟩
          · exact ⟨_,upperVertices_subset _ (mem_upperChain.mp (List.getLast_mem empty)),rfl⟩
      obtain ⟨a,ha,rfl⟩ := owner
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨_,mx,(vertical_frontier_one gp dis ha hx.1.2 px).symm⟩))
  have boundA : A.card ≤ 2*v.patch.length := calc
    _ ≤ ∑ a ∈ v.patch.toFinset, (W a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ v.patch.toFinset, 2 := Finset.sum_le_sum (fun a _ => small a)
    _ ≤ _ := by simp [Nat.mul_comm 2, List.toFinset_card_le]
  have boundB : B.card ≤ 2 := by
    apply (List.toFinset_card_le _).trans
    simp only [List.length_map]
    dsimp [ends,endColumns]
    split <;> simp
  refine ⟨(A ∪ B).filter (· ∈ X),?_,?_⟩
  · ext p
    exact Finset.mem_filter.trans ⟨And.right,fun hx => ⟨cover hx,hx⟩⟩
  · have := v.patch_length
    exact (Finset.card_filter_le ..).trans ((Finset.card_union_le ..).trans (by omega))

end DCH.Merger.SpliceView
