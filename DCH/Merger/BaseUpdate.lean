module

public import DCH.Merger.WindowScan
public import DCH.Merger.Direction
import Mathlib.Tactic

/-! # Base-side replacements of a singleton merger

Visibility with one opposite input depends only on the vertex and its two
base-chain neighbors. A splice modifies such a triple only at the two
surviving end records and the supplied fresh records.
-/

@[expose] public section

namespace DCH.Merger

/-- Visibility of an existing base vertex after inserting `c`. The endpoint
branches use the unbounded outer part of the vertex's normal cone. -/
noncomputable def Neighbors.withSingleton (N : Neighbors) (c : Point) : Bool :=
  if N.point.1 < c.1 then
    N.prev.all (fun l => decide (edgeSlope N.point c < edgeSlope l N.point))
  else if c.1 < N.point.1 then
    N.next.all (fun r => decide (edgeSlope N.point r < edgeSlope c N.point))
  else decide (c.2 < N.point.2)

theorem Neighbors.Valid.withSingleton_of_ne {B : Finset Point} {N : Neighbors}
    (h : N.Valid B) (c : Point) (hn : c ≠ N.point) :
    N.withSingleton c = true ↔ N.point ∈ upperVertices (insert c B : Finset Point) := by
  obtain ⟨hp,hcol,htri⟩ := upperVertex_iff_slopes.mp h.vertex
  unfold Neighbors.withSingleton
  split
  next hpc =>
    cases hprev : N.prev with
    | none =>
      simp only [Option.all_none,true_iff]
      have hfirst := h.prev_ok
      rw [hprev] at hfirst
      have hxmin : ∀ q ∈ B, N.point.1 ≤ q.1 := by
        intro q hq
        have hc := subset_upperClosure (↑B : Set Point) hq
        rw [← upperClosure_upperVertices] at hc
        have hver : (↑(vertexFinset B) : Set Point) = upperVertices B := by ext; simp
        rw [← hver] at hc
        exact VertexRays.closure_x_ge (fun q hq => hfirst q (mem_vertexFinset.mp hq)) hc
      apply upperVertex_iff_slopes.mpr
      refine ⟨Finset.mem_insert_of_mem hp, ?_,?_⟩
      · intro q hq he hneq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact (hpc.ne' he).elim
        · exact hcol _ hq he hneq
      · intro l hl r _ hlp
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact (hpc.asymm hlp).elim
        · exact (hlp.not_ge (hxmin l hl)).elim
    | some l =>
      have e := h.prev_ok
      rw [hprev] at e
      simp only [Option.all_some,decide_eq_true_eq]
      constructor
      · intro hs
        apply upperVertex_iff_slopes.mpr
        refine ⟨Finset.mem_insert_of_mem hp, ?_,?_⟩
        · intro q hq he hneq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact (hpc.ne' he).elim
          · exact hcol _ hq he hneq
        · intro a ha b hb hap hpb
          rcases Finset.mem_insert.mp ha with rfl | haB
          · exact (hpc.asymm hap).elim
          rcases Finset.mem_insert.mp hb with rfl | hbB
          · have he := (le_edgeHeight_iff _ _ _).mp (upperEdge_support e a (subset_upperClosure _ haB))
            rw [dual_eq_slope e.2.2.1] at he
            exact hs.trans_le ((dual_le_left hap _).mp he)
          · exact htri _ haB _ hbB hap hpb
      · intro hv
        exact upperVertex_slopes hv (Finset.mem_insert_of_mem (upperVertices_subset _ e.1))
          (Finset.mem_insert_self ..) e.2.2.1 hpc
  next hpc =>
    split
    next hcp =>
      cases hnext : N.next with
      | none =>
        simp only [Option.all_none,true_iff]
        have hlast := h.next_ok
        rw [hnext] at hlast
        have hxmax : ∀ q ∈ B, q.1 ≤ N.point.1 := by
          intro q hq
          have hc := subset_upperClosure (↑B : Set Point) hq
          rw [← upperClosure_upperVertices] at hc
          have hver : (↑(vertexFinset B) : Set Point) = upperVertices B := by ext; simp
          rw [← hver] at hc
          exact VertexRays.closure_x_le (fun q hq => hlast q (mem_vertexFinset.mp hq)) hc
        apply upperVertex_iff_slopes.mpr
        refine ⟨Finset.mem_insert_of_mem hp, ?_,?_⟩
        · intro q hq he hneq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact (hcp.ne he).elim
          · exact hcol _ hq he hneq
        · intro l _ r hr _ hpr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact (hcp.asymm hpr).elim
          · exact (hpr.not_ge (hxmax r hr)).elim
      | some r =>
        have e := h.next_ok
        rw [hnext] at e
        simp only [Option.all_some,decide_eq_true_eq]
        constructor
        · intro hs
          apply upperVertex_iff_slopes.mpr
          refine ⟨Finset.mem_insert_of_mem hp, ?_,?_⟩
          · intro q hq he hneq
            rcases Finset.mem_insert.mp hq with rfl | hq
            · exact (hcp.ne he).elim
            · exact hcol _ hq he hneq
          · intro a ha b hb hap hpb
            rcases Finset.mem_insert.mp hb with rfl | hbB
            · exact (hcp.asymm hpb).elim
            rcases Finset.mem_insert.mp ha with rfl | haB
            · have he := (le_edgeHeight_iff _ _ _).mp (upperEdge_support e b (subset_upperClosure _ hbB))
              exact ((dual_le_right hpb _).mp he).trans_lt hs
            · exact htri _ haB _ hbB hap hpb
        · intro hv
          exact upperVertex_slopes hv (Finset.mem_insert_self ..)
            (Finset.mem_insert_of_mem (upperVertices_subset _ e.2.1)) hcp e.2.2.1
    next hcp =>
      have heq : c.1 = N.point.1 := le_antisymm (le_of_not_gt hpc) (le_of_not_gt hcp)
      simp only [decide_eq_true_eq]
      constructor
      · intro hy
        apply upperVertex_iff_slopes.mpr
        refine ⟨Finset.mem_insert_of_mem hp,?_,?_⟩
        · intro q hq he hneq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hy
          · exact hcol _ hq he hneq
        · intro a ha b hb hap hpb
          rcases Finset.mem_insert.mp ha with rfl | haB
          · exact (hap.ne heq).elim
          rcases Finset.mem_insert.mp hb with rfl | hbB
          · exact (hpb.ne' heq).elim
          exact htri _ haB _ hbB hap hpb
      · intro hv
        exact upperVertex_column hv (Finset.mem_insert_self ..) heq hn

theorem Neighbors.Valid.withSingleton_correct {B : Finset Point} {N : Neighbors}
    (h : N.Valid B) (c : Point) (hnew : c ∉ B) :
    N.withSingleton c = true ↔ N.point ∈ upperVertices (insert c B : Finset Point) :=
  h.withSingleton_of_ne c (fun eq => hnew (eq ▸ upperVertices_subset _ h.vertex))

/-- As long as the base vertex's two links have stayed the same, its
visibility relative to a fixed opposite singleton has stayed the same. -/
theorem singleton_visibility_local {B B' : Finset Point} {c : Point} {N : Neighbors}
    (h : N.Valid B) (h' : N.Valid B') (hc : c ∉ B) (hc' : c ∉ B') :
    N.point ∈ upperVertices (insert c B : Finset Point) ↔
      N.point ∈ upperVertices (insert c B' : Finset Point) :=
  (h.withSingleton_correct c hc).symm.trans (h'.withSingleton_correct c hc')

end DCH.Merger
