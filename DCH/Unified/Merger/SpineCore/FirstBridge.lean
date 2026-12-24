module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalCrossed
public import DCH.Unified.Merger.DisjointCoreCreate.Transverse
public import DCH.Merger.CrossingUnique
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Rim Tie Overlay Set DisjointCoreWindow

structure FirstBridge (J : Inputs) (l r : Point) : Prop where
  mixed : (l,r) ∈ (initialBridges J.left J.right).1
  west : l ∈ J.left.toFinset
  east : r ∈ J.right.toFinset
  least : ∀ z ∈ upperVertices J.left.toFinset, l.1 ≤ z.1

theorem first_bridge {I : Inputs} (legal : I.Legal) :
    ∀ᶠ t in levels, ∃ l r, FirstBridge (painted t I ∅) l r := by
  filter_upwards [supported I.points,TieBookWrapper.padded legal ∅] with t sup pad
  obtain ⟨hs,C,hc⟩ := sup
  unfold painted at *
  rw [PosState.painted_eq I ∅ hc] at pad ⊢
  let f := guards t.1
  let A := f.pad I
  let J := C.paint ∅ A
  let top := C.top A ∅
  have sub := Finset.Subset.refl I.points
  obtain ⟨_,_,w⟩ := History.wings ∅ legal hs sub C
  have shape : J.visible = [top f.outer.left] ++ top f.gate.left ::
      (f.inner.wrap I.visible ++ [f.gate.right,f.outer.right]).map top := by
    unfold J A
    rw [C.visible (Tie.confined f sub) (Tie.guarded hs sub),hs.visible sub]
    simp [Rim.Frame.visible,Ends.wrap,top,A,f,List.map_append]
  have outer : f.outer.left ∈ A.left := by simp [A,Rim.Frame.pad,Rim.Frame.left,Ends.wrap]
  have eq : top f.outer.left = C.cell ∅ false f.outer.left := by
    simp [top,Coding.top,Coding.cell,key,leader,outer]
  have left : top f.outer.left ∈ J.left.toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,outer,eq.symm⟩)
  have one : top f.gate.left ∉ J.left :=
    fun m => Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr m) w.first
  have two : top f.outer.left ∉ J.right :=
    fun m => Finset.disjoint_left.mp pad.apart left (List.mem_toFinset.mpr m)
  refine ⟨top f.outer.left,top f.gate.left,?_,left,w.first,?_⟩
  · rw [initialBridges_correct J pad.legal]
    exact ⟨Publish.previous_of_cut shape,by simp [chooseSide,one,Inputs.side,two]⟩
  have head : UpperChain J.left.toFinset = [] ++ top f.outer.left ::
      ((f.inner.wrap I.left ++ [f.outer.right]).map (C.cell ∅ false)) := by
    rw [← pad.legal.1,eq]
    simp [f,Coding.paint,Rim.Frame.pad,Rim.Frame.left,Ends.wrap]
  exact Publish.previous_of_cut head

/-- A common roof point no farther east than the first gate is unique. -/
theorem FirstBridge.unique {J : Inputs} {l r x y : Point} (b : FirstBridge J l r)
    (legal : J.Legal) (gp : GeneralPosition J.points) (apart : Disjoint J.left.toFinset J.right.toFinset)
    (nested : Nested J.left.toFinset J.right.toFinset x y) :
    ∃ e : Point, ∀ q ∈ upperHull J.left.toFinset, q ∈ upperHull J.right.toFinset →
      q.1 ≤ r.1 → q = e := by
  have edge := ((initialBridges_correct J legal l r).mp b.mixed).1
  obtain ⟨a,c,event⟩ := DisjointCoreCreate.Bridge.event gp apart edge b.west b.east
  obtain ⟨u,v,e,au,vc,xa,xc,ya,yc,sl,span⟩ := DisjointCoreCreate.Bridge.west nested event
  refine ⟨e,fun q s t h => ?_⟩
  obtain ⟨p,m,lt⟩ := (nested.common s t).1.1
  exact transverse_unique_under_bridge edge b.west b.east span au vc xa xc ya yc sl s t
    (nested.common s t).1 (nested.common s t).2
    ⟨(b.least _ (mem_upperChain.mp m)).trans lt.le,h⟩

end DCH.Unified.Merger.SpineCore
