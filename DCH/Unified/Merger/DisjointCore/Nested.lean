module
public import DCH.Unified.Merger.DisjointCore.Seed
public import DCH.Merger.RimWings
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open Set Overlay Rim Tie PerturbCmp Filter
variable {R : Finset Point} {I : Inputs} {p : Point} {C : Coding R}

private theorem still_hidden (domain : I.points ⊆ R) (legal : I.Legal) (mp : p ∈ I.right)
    (hid : p ∈ interior (upperClosure I.left.toFinset)) :
    C.cell ∅ true p ∈ interior (upperClosure (C.paint ∅ I).left.toFinset) := by
  let A : Inputs := ⟨I.left,[p]⟩
  have sub : A.points ⊆ R := by
    intro v m
    apply domain
    rcases Finset.mem_union.mp m with l|r
    · exact Finset.mem_union_left _ l
    have e : v = p := by simpa [A] using r
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (e.symm ▸ mp))
  have same : upperClosure A.points = upperClosure I.left.toFinset := by
    refine le_antisymm (upperClosure_min ?_) (upperClosure_mono
      (show (↑I.left.toFinset : Set Point) ⊆ ↑A.points from Finset.subset_union_left))
    intro v hv
    rcases Finset.mem_union.mp hv with l|r
    · exact subset_upperClosure _ l
    have e : v = p := by simpa [A] using r
    exact e.symm ▸ interior_subset hid
  have vis : A.visible = I.left := (chain_eq_closure same).trans legal.1.symm
  have gd : Guarded A := by
    intro v _ u hu eq
    have e : u = p := List.mem_singleton.mp hu
    rw [← eq,e]
    obtain ⟨⟨l,lm,lo⟩,r,rm,hi⟩ := (interior_iff_roof.mp hid).1
    exact ⟨⟨l,Tie.visible_point (I:=A) (vis.symm ▸ legal.1.symm ▸ lm),lo⟩,
      r,Tie.visible_point (I:=A) (vis.symm ▸ legal.1.symm ▸ rm),hi⟩
  let J := C.paint ∅ I
  let q := C.cell ∅ true p
  have mq : q ∈ J.right.toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem mp)
  have small : (↑(upperVertices (C.paint ∅ A).points) : Set Point) ⊆ ↑J.left.toFinset := by
    intro v m
    have show_ : v ∈ (C.paint ∅ A).visible := mem_upperChain.mpr m
    rw [C.visible sub gd,vis] at show_
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp show_
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨x,mx,by simp [Coding.top,Coding.cell,key,leader,A,mx]⟩
  have live : q ∈ (C.paint ∅ A).points :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self))
  have below := upperClosure_mono small
  rw [upperClosure_upperVertices] at below
  have cl := below (subset_upperClosure _ live)
  by_contra no
  have gp : GeneralPosition (J.right.toFinset ∪ J.left.toFinset : Finset Point) := by
    rw [Finset.union_comm];exact C.gp domain legal ∅
  exact no_partner_boundary gp mq (Finset.disjoint_left.mp (C.disjoint domain ∅).symm mq)
    ⟨subset_closure cl,no⟩

theorem paint_nested (domain : I.points ⊆ R) (legal : I.Legal) {l r : Point}
    (n : Nested I.left.toFinset I.right.toFinset l r) :
    let J := C.paint ∅ I
    Nested J.left.toFinset J.right.toFinset (C.cell ∅ true l) (C.cell ∅ true r) := by
  intro J
  have lm := List.mem_toFinset.mp (upperVertices_subset _ n.left)
  have rm := List.mem_toFinset.mp (upperVertices_subset _ n.right)
  have lt (x y) (mx : x ∈ I.right) (my : y ∈ I.right) (h : x.1 ≤ y.1) :
      (C.cell ∅ true x).1 ≤ (C.cell ∅ true y).1 := by
    by_cases e : x = y
    · rw [e]
    have strict := h.lt_of_ne (fun eq => e (upperVertex_x_injective (S:=↑I.right.toFinset) (mem_upperChain.mp (legal.2 ▸ mx))
      (mem_upperChain.mp (legal.2 ▸ my)) eq))
    exact (C.order (mark ∅ true x) (mem_pool.mpr (domain (side_in (d:=true) mx)))
      (mark ∅ true y) (mem_pool.mpr (domain (side_in (d:=true) my))) strict).le
  refine ⟨?_,?_,?_,?_,still_hidden domain legal lm n.low,still_hidden domain legal rm n.high⟩
  · rw [← mem_upperChain,← (C.legal domain legal ∅).2];exact List.mem_map_of_mem lm
  · rw [← mem_upperChain,← (C.legal domain legal ∅).2];exact List.mem_map_of_mem rm
  · intro z m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact lt l p lm mp (n.lower p (List.mem_toFinset.mpr mp))
  intro z m
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact lt p r mp rm (n.upper p (List.mem_toFinset.mpr mp))


theorem seed_nested (legal : I.Legal) :
    ∀ᶠ t in levels, let J := painted t I ∅
      ∃ l r, Nested J.left.toFinset J.right.toFinset l r := by
  filter_upwards [supported I.points] with t sup
  obtain ⟨hs,C,hc⟩ := sup
  have sub := Finset.Subset.refl I.points
  have w := hs.wings (I:=I) sub
  unfold painted
  rw [PosState.painted_eq I ∅ hc]
  exact ⟨_,_,paint_nested (C:=C) (Tie.confined _ sub) (hs.legal sub legal) w.toNested⟩

end DCH.Unified.Merger.DisjointCore
