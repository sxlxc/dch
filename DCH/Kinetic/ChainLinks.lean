module

public import DCH.Kinetic.ChainSearch
public import DCH.Incremental.Seek

/-! The records in the searchable chain contain both adjacent vertices.
The ordered vertex list reported by Join--Delete suffices to construct
these records in one pass, including its two end vertices. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.ChainTree

open Merger

def links (lo : Option Point) : List Point → Option Point → List Neighbors
  | [], _ => []
  | a::xs, hi => ⟨lo,a,xs.head?.or hi⟩ :: links (some a) xs hi

theorem links_points (lo) (xs : List Point) (hi) :
    (links lo xs hi).map Neighbors.point = xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih => simp [links,ih]

theorem links_append (lo) (xs ys : List Point) (hi) :
    links lo (xs++ys) hi =
      links lo xs (ys.head?.or hi) ++ links (xs.getLast?.or lo) ys hi := by
  induction xs generalizing lo with
  | nil => simp [links]
  | cons a xs ih =>
    simp only [List.cons_append,links,List.cons_append,List.cons.injEq]
    constructor
    · cases xs <;> rfl
    · rw [ih]
      cases xs with
      | nil => rfl
      | cons b bs => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]

theorem endpoints_valid {S : Finset Point} (l : List Point) (a : Point) (r : List Point)
    (chain : UpperChain S = l++a::r) : (Neighbors.mk l.getLast? a r.head?).Valid S := by
  have vert (z : Point) : z ∈ upperVertices S ↔ z ∈ l++a::r := by rw [←mem_upperChain,chain]
  have ordered := upperChain_increasing S
  rw [chain] at ordered
  have adj (L R : List Point) (u v : Point) (shape : UpperChain S = L++u::v::R) :
      Adjacent (upperVertices S) u v := by
    have sort := upperChain_increasing S
    rw [shape] at sort
    obtain ⟨_,both,before⟩ := List.pairwise_append.mp sort
    obtain ⟨fromU,afterU⟩ := List.pairwise_cons.mp both
    obtain ⟨fromV,_⟩ := List.pairwise_cons.mp afterU
    have data (z : Point) : z ∈ upperVertices S ↔ z ∈ L++u::v::R := by rw [←mem_upperChain,shape]
    refine ⟨(data _).mpr (by simp),(data _).mpr (by simp),fromU _ (by simp),?_⟩
    intro q mem uq
    rcases List.mem_append.mp ((data _).mp mem) with left | inside
    · exact ((before q left u (by simp)).asymm uq).elim
    · rcases List.mem_cons.mp inside with rfl | other
      · exact uq.false.elim
      · rcases List.mem_cons.mp other with rfl | tail
        · exact le_rfl
        · exact (fromV _ tail).le
  refine ⟨(vert _).mpr (by simp),?_,?_⟩
  · cases h : l.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp h
      change ∀ x ∈ upperVertices S, a.1 ≤ x.1
      intro x hx
      rcases List.mem_cons.mp ((vert x).mp hx) with rfl | tail
      · exact le_rfl
      · exact (List.pairwise_cons.mp ordered |>.1 x tail).le
    | some u =>
      obtain ⟨L,rfl⟩ := List.getLast?_eq_some_iff.mp h
      apply adj L r u a
      simpa [List.append_assoc] using chain
  · cases h : r.head? with
    | none =>
      obtain rfl := List.head?_eq_none_iff.mp h
      change ∀ x ∈ upperVertices S, x.1 ≤ a.1
      intro x hx
      rcases List.mem_append.mp ((vert x).mp hx) with left | ha
      · exact (List.pairwise_append.mp ordered |>.2.2 x left a (by simp)).le
      · obtain rfl := List.mem_singleton.mp ha
        exact le_rfl
    | some v =>
      obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp h
      exact adj l R a v chain

theorem links_element {xs : List Point} {lo hi n} (mem : n ∈ links lo xs hi) :
    ∃ l r, xs = l++n.point::r ∧ n.prev = l.getLast?.or lo ∧ n.next = r.head?.or hi := by
  induction xs generalizing lo with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨[],xs,rfl,rfl,rfl⟩
    · obtain ⟨l,r,eq,pr,su⟩ := ih h
      refine ⟨a::l,r,congrArg (List.cons a) eq,?_,su⟩
      rw [pr]
      cases l with
      | nil => rfl
      | cons b bs => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]

def chainRecords (S : Finset Point) := (links none (UpperChain S) none).reverse

theorem record_valid {S n} (mem : n ∈ chainRecords S) : n.Valid S := by
  obtain ⟨l,r,eq,p,q⟩ := links_element (List.mem_reverse.mp mem)
  have valid := endpoints_valid l n.point r eq
  obtain ⟨lo,a,hi⟩ := n
  simp only [Option.or_none] at p q
  exact p ▸ q ▸ valid

theorem record_points (S : Finset Point) :
    (chainRecords S).map Neighbors.point = (UpperChain S).reverse := by
  simp [chainRecords,List.map_reverse,links_points]

theorem record_order (S : Finset Point) :
    (chainRecords S).Pairwise (fun a b => b.point.1 < a.point.1) := by
  apply (List.pairwise_map (R := fun (p q : Point) => q.1 < p.1) (f := Neighbors.point)).mp
  rw [record_points,List.pairwise_reverse]
  exact upperChain_increasing S

end DCH.Kinetic.ChainTree
