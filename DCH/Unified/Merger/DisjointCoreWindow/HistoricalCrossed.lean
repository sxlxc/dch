module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalNested
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open DCH.Merger DisjointCore
open scoped Classical
variable (K : Finset Point)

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

theorem wings (legal : I.Legal) (hs : f.Suitable R) (sub : I.points ⊆ R)
    (C : Coding (f.full R)) :
    let J := C.paint K (f.pad I)
    ∃ l r, Wings J.left.toFinset J.right.toFinset l r
      (C.top (f.pad I) K f.gate.left) (C.top (f.pad I) K f.gate.right) := by
  intro J
  let A := f.pad I
  let top := C.top A K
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
    change top v ∈ (C.paint K A).visible
    rw [C.visible dom (Tie.guarded hs sub)]
    exact List.mem_map_of_mem (mem_upperChain.mpr m)
  have pool_ (v : Point) (m : v ∈ upperVertices A.points) : key A K v ∈ pool (f.full R) :=
    mem_pool.mpr (dom (upperVertices_subset _ m))
  have n := nested K (C:=C) dom (hs.legal sub legal) w.toNested
  exact ⟨_,_,n,mem _ w.first (.inl rfl),mem _ w.last (.inr rfl),vis _ w.leftTop,
    vis _ w.rightTop,C.order _ (pool_ _ w.leftTop) _ (pool_ _ w.rightTop) w.order⟩

theorem crossed (legal : I.Legal) :
    ∀ᶠ t in levels, let J := painted t I K
      Crossed J.left.toFinset J.right.toFinset ∧ Crossed J.right.toFinset J.left.toFinset := by
  filter_upwards [supported I.points,TieBookWrapper.padded legal K] with t sup pad
  obtain ⟨hs,C,hc⟩ := sup
  unfold painted at *
  rw [PosState.painted_eq I K hc] at pad ⊢
  obtain ⟨_,_,w⟩ := wings K legal hs (Finset.Subset.refl _) C
  have cross := (w.cover pad.general pad.apart).1
  exact ⟨cross,Rim.turn cross⟩

end DCH.Unified.Merger.DisjointCoreWindow.History
