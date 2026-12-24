module
public import DCH.Unified.Merger.DisjointCore.Crossing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open Rim Tie Filter PerturbCmp Seeding
variable {I : Inputs} {R : Finset Point} {f : Rim.Frame}

private theorem gate_only_right (hs : f.Suitable R) (sub : I.points ⊆ R) {p : Point}
    (gate : p = f.gate.left ∨ p = f.gate.right) : p ∉ (f.pad I).left := by
  intro m
  have west := List.mem_toFinset.mpr m
  rw [(Rim.Frame.sides _ _).1] at west
  have middle : p ∈ f.middle R := Ends.mem.mpr (by tauto)
  obtain ⟨a,b⟩ := hs.c.fresh.absent middle
  have below : p ∈ f.first R := by
    rcases Ends.mem.mp west with e|e|h
    · contradiction
    · contradiction
    exact f.inner.mono ((Rim.Frame.members I).1.trans sub) h
  obtain ⟨c,d⟩ := hs.b.fresh.absent below
  exact gate.elim c d

theorem paint_wings (legal : I.Legal) (hs : f.Suitable R) (sub : I.points ⊆ R)
    (C : Coding (f.full R)) :
    let J := C.paint ∅ (f.pad I)
    ∃ l r p q, Wings J.left.toFinset J.right.toFinset l r p q := by
  intro J
  let A := f.pad I
  let top := C.top A ∅
  have dom := Tie.confined f sub
  have w := hs.wings sub
  have mem (v : Point) (m : v ∈ A.right.toFinset)
      (g : v = f.gate.left ∨ v = f.gate.right) : top v ∈ J.right.toFinset := by
    have rm := List.mem_toFinset.mp m
    have lm : v ∉ A.left := gate_only_right hs sub g
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,rm,by
      simp [top,Coding.top,Coding.cell,key,leader,lm,rm]⟩)
  have vis (v : Point) (m : v ∈ upperVertices A.points) : top v ∈ upperVertices J.points := by
    rw [← mem_upperChain]
    change top v ∈ (C.paint ∅ A).visible
    rw [C.visible dom (Tie.guarded hs sub)]
    exact List.mem_map_of_mem (mem_upperChain.mpr m)
  have pool_ (v : Point) (m : v ∈ upperVertices A.points) : key A ∅ v ∈ pool (f.full R) :=
    mem_pool.mpr (dom (upperVertices_subset _ m))
  have n := paint_nested (C:=C) dom (hs.legal sub legal) w.toNested
  exact ⟨_,_,_,_,n,mem _ w.first (.inl rfl),mem _ w.last (.inr rfl),vis _ w.leftTop,
    vis _ w.rightTop,C.order _ (pool_ _ w.leftTop) _ (pool_ _ w.rightTop) w.order⟩

theorem seed_crossed (legal : I.Legal) :
    ∀ᶠ t in levels, let J := painted t I ∅
      Crossed J.left.toFinset J.right.toFinset ∧ Crossed J.right.toFinset J.left.toFinset := by
  filter_upwards [supported I.points,TieBookWrapper.padded legal ∅] with t sup pad
  obtain ⟨hs,C,hc⟩ := sup
  unfold painted at *
  rw [PosState.painted_eq I ∅ hc] at pad ⊢
  obtain ⟨_,_,_,_,w⟩ := paint_wings legal hs (Finset.Subset.refl _) C
  have cross := (w.cover pad.general pad.apart).1
  exact ⟨cross,Rim.turn cross⟩

/-- This holds before choosing any heap or archive. In particular even
empty public packets require equality tests away from all source columns. -/
theorem seed_no_vertex (legal : I.Legal) :
    ∀ᶠ t in levels, let J := painted t I ∅
      ∃ e f : EdgeEquality J.left.toFinset J.right.toFinset ∅,
        e.point.1 < f.point.1 ∧ ∀ p ∈ J.points, p.1 ≠ e.point.1 ∧ p.1 ≠ f.point.1 := by
  filter_upwards [seed_crossed legal,TieBookWrapper.padded legal ∅] with t cross pad
  obtain ⟨⟨e,f,c,d,ec,fd,lt,_⟩,_⟩ := cross
  refine ⟨e,f,lt,?_⟩
  intro p m
  rcases Finset.mem_union.mp m with l|r
  · have v := mem_upperChain.mp (pad.legal.1 ▸ List.mem_toFinset.mp l)
    exact ⟨e.no_vertex v,f.no_vertex v⟩
  have v := mem_upperChain.mp (pad.legal.2 ▸ List.mem_toFinset.mp r)
  rw [← ec,← fd]
  exact ⟨c.no_vertex v,d.no_vertex v⟩

end DCH.Unified.Merger.DisjointCore
