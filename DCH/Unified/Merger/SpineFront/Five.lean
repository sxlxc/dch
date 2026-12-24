module
public import DCH.Unified.Merger.SpineCore
public import DCH.Unified.Merger.DisjointCoreFront
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Rim Tie

/-- Five public points on the right, with only padding on the left. -/
structure Five (A : Inputs) (ys : List Point) : Prop where
  size : ys.length = 5
  shape : ∃ a l r z h g j n : Point, A.left = [a,l,r,z] ∧
    A.right = [h,g] ++ ys ++ [j,n] ∧ A.visible = [a,g,l] ++ ys ++ [r,j,z] ∧
    Covers A.left.toFinset A.right.toFinset g.1 j.1

variable {I : Inputs}

theorem five (ok : I.Legal) (empty : I.left = []) (len : I.right.length = 5) :
    ∀ᶠ τ in levels, Five (painted τ I ∅) (TieBookWrapper.encode τ true I.right) := by
  filter_upwards [supported I.points,TieBookWrapper.padded ok ∅] with τ sup pad
  obtain ⟨hs,C,hc⟩ := sup
  unfold painted at *
  rw [PosState.painted_eq I ∅ hc] at pad ⊢
  let f := guards τ.1
  let A := f.pad I
  let J := C.paint ∅ A
  let top := C.top A ∅
  have sub := Finset.Subset.refl I.points
  obtain ⟨_,_,w⟩ := History.wings ∅ ok hs sub C
  have gate (p : Point) (m : top p ∈ J.right.toFinset) (n : p ∈ A.right) :
      top p = C.cell ∅ true p := by
    have away : p ∉ A.left := by
      intro hit
      have eq : top p = C.cell ∅ false p := by simp [top,Coding.top,Coding.cell,key,leader,hit]
      exact Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨_,hit,eq.symm⟩)) m
    simp [top,Coding.top,Coding.cell,key,leader,n,away]
  have gl := gate f.gate.left w.first (by simp [A,Frame.pad,Frame.right,Ends.wrap])
  have gr := gate f.gate.right w.last (by simp [A,Frame.pad,Frame.right,Ends.wrap])
  have left (p : Point) (m : p ∈ A.left) : top p = C.cell ∅ false p := by
    simp [top,Coding.top,Coding.cell,key,leader,m]
  have pts : I.visible = I.right := by simp [Inputs.visible,Inputs.points,empty,←ok.2]
  have mid : I.right.map top = TieBookWrapper.encode τ true I.right := by
    apply List.map_congr_left
    intro q mq
    have mem : q ∈ I.points := side_in (d:=true) mq
    simp only [top,A,Coding.top,key,f,Function.comp_apply,TieBookWrapper.padLeader hs mem,hc]
    simp [leader,mq,empty]
  refine ⟨by simp [TieBookWrapper.encode,len],top f.outer.left,top f.inner.left,
    top f.inner.right,top f.outer.right,C.cell ∅ true f.hidden.left,top f.gate.left,
    top f.gate.right,C.cell ∅ true f.hidden.right,?_,?_,?_,
    (w.cover pad.general pad.apart).2.1⟩
  · rw [left _ (by simp [A,Frame.pad,Frame.left,Ends.wrap]),
      left _ (by simp [A,Frame.pad,Frame.left,Ends.wrap]),
      left _ (by simp [A,Frame.pad,Frame.left,Ends.wrap]),
      left _ (by simp [A,Frame.pad,Frame.left,Ends.wrap])]
    simp [Coding.paint,Frame.pad,Frame.left,Ends.wrap,empty,f]
  · rw [gl,gr]
    simp [Coding.paint,Frame.pad,Frame.right,Ends.wrap,Coding.cell,TieBookWrapper.encode,hc,f]
  rw [C.visible (Tie.confined f sub) (Tie.guarded hs sub),hs.visible sub,pts,←mid]
  simp [Frame.visible,Ends.wrap,top,A,f]

end DCH.Unified.Merger.SpineFront
