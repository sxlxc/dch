module
public import DCH.Unified.Merger.DisjointCoreFront.ShadowSide
public import DCH.Unified.Merger.DisjointCoreFront.ShadowFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open DCH.Unified.JoinDelete (optPtr)
open Filter PerturbCmp Shadow
open scoped Classical

variable {lane : List Loc} {v : Loc} {n p : Option Loc} {t : Params} {S : Finset Point}

structure ChainAt (lane : List Loc) (t : Params) (S : Finset Point) : Prop where
  order : lane.map (Loc.eval t) = UpperChain S
  full : (lane.map (Loc.eval t)).toFinset = S

theorem ChainAt.all (a : ChainAt lane t S) {z : Point} (m : z ∈ S) :
    ∃ i, ∃ h : i < lane.length, lane[i].eval t = z := by
  rw [← a.full,List.mem_toFinset,List.mem_map] at m
  obtain ⟨w,h,rfl⟩ := m
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,k,rfl⟩

theorem ChainAt.lt (a : ChainAt lane t S) {i j : ℕ}
    (hi : i < lane.length) (hj : j < lane.length) (lt : i < j) :
    (lane[i].eval t).1 < (lane[j].eval t).1 := by
  have ord := upperChain_increasing S
  rw [← a.order] at ord
  have e := List.pairwise_iff_getElem.mp ord i j (by simpa) (by simpa) lt
  rw [List.getElem_map,List.getElem_map] at e
  exact e

theorem ChainAt.edge (a : ChainAt lane t S) {i : ℕ} (hi : i+1 < lane.length) :
    Adjacent (upperVertices S) (lane[i]'(by omega) |>.eval t) (lane[i+1].eval t) := by
  have mem (j) (hj : j < lane.length) : lane[j].eval t ∈ upperVertices S := by
    rw [← mem_upperChain,← a.order]
    exact List.mem_map_of_mem (List.getElem_mem hj)
  refine ⟨mem _ _,mem _ _,a.lt _ _ (by omega),?_⟩
  intro z m h
  obtain ⟨j,hj,rfl⟩ := a.all (upperVertices_subset _ m)
  rcases lt_trichotomy j i with l|rfl|r
  · exact (h.asymm (a.lt hj (by omega) l)).elim
  · exact (lt_irrefl _ h).elim
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ j by omega) with rfl|lt
  · exact le_rfl
  exact (a.lt hi hj lt).le

theorem shadow_rays (a : ChainAt lane t S) (adj : ShadowNeighbors lane v n p)
    (ray : VertexRays S (v.eval t)) :
    (∀ w ∈ n, Directed false (v.eval t) (w.eval t)) ∧
    (∀ w ∈ p, Directed true (v.eval t) (w.eval t)) ∧
    ray.toRight = n.map (fun w => edgeSlope (v.eval t) (w.eval t)) ∧
    ray.toLeft = p.map (fun w => edgeSlope (w.eval t) (v.eval t)) := by
  obtain ⟨i,hi,rfl,rfl,rfl⟩ := adj
  have right : (∀ w ∈ lane[i+1]?, Directed false (lane[i].eval t) (w.eval t)) ∧
      ray.toRight = lane[i+1]?.map (fun w => edgeSlope (lane[i].eval t) (w.eval t)) := by
    by_cases e : i+1 < lane.length
    · rw [List.getElem?_eq_getElem e]
      exact ⟨by simpa [Directed] using (a.edge e).2.2.1,ray.right_of_adjacent (a.edge e)⟩
    rw [List.getElem?_eq_none (by omega)]
    refine ⟨by simp,?_⟩
    have r := ray.rightEdge
    cases d : ray.toRight with
    | none => rfl
    | some m =>
      rw [d] at r
      obtain ⟨z,hz,lt,_⟩ := r.1
      obtain ⟨j,hj,rfl⟩ := a.all hz
      rcases eq_or_ne j i with rfl|ne
      · exact (lt_irrefl _ lt).elim
      exact (lt.asymm (a.lt hj hi (by omega))).elim
  refine ⟨right.1,?_,right.2,?_⟩
  · cases i with
    | zero => simp
    | succ j =>
      simp [List.getLast?_take,show j < lane.length by omega,Directed]
      exact (a.edge hi).2.2.1
  cases i with
  | zero =>
    simp
    have l := ray.leftEdge
    cases d : ray.toLeft with
    | none => rfl
    | some m =>
      rw [d] at l
      obtain ⟨z,hz,lt,_⟩ := l.1
      obtain ⟨j,hj,rfl⟩ := a.all hz
      cases j with
      | zero => exact (lt_irrefl _ lt).elim
      | succ j => exact (lt.asymm (a.lt hi hj (by omega))).elim
  | succ j =>
    simpa [List.getLast?_take,hi.le,show j < lane.length by omega] using
      ray.left_of_adjacent (a.edge hi)

end DCH.Unified.Merger.DisjointCoreFront
