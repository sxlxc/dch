module
public import DCH.Unified.Merger.SpineFront.Pins
public import DCH.Unified.Merger.DisjointCoreFront
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Rim Tie

/-- The visible padding alternates around a single exposed right vertex. -/
def SingleShape (A : Inputs) :=
  ∃ a l r z h g y j n : Point, A.left = [a,l,r,z] ∧
    A.right = [h,g,y,j,n] ∧ A.visible = [a,g,l,y,r,j,z]

variable {I : Inputs}

theorem singleShape (ok : I.Legal) (empty : I.left = []) {p : Point} (one : I.right = [p]) :
    ∀ᶠ τ in levels, SingleShape (painted τ I ∅) := by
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
  have mid : top p = C.cell ∅ true p := by
    have mp : p ∈ I.points := by simp [Inputs.points,one]
    change C.send (mark ∅ (leader ((guards τ.1).pad I) ∅ p) p) = C.send (mark ∅ true p)
    rw [TieBookWrapper.padLeader hs mp];simp [leader,empty,one]
  refine ⟨top f.outer.left,top f.inner.left,
    top f.inner.right,top f.outer.right,C.cell ∅ true f.hidden.left,top f.gate.left,
    top p,top f.gate.right,C.cell ∅ true f.hidden.right,?_,?_,?_⟩
  · rw [left _ (by simp [A,Frame.pad,Frame.left,Ends.wrap]),
      left _ (by simp [A,Frame.pad,Frame.left,Ends.wrap]),
      left _ (by simp [A,Frame.pad,Frame.left,Ends.wrap]),
      left _ (by simp [A,Frame.pad,Frame.left,Ends.wrap])]
    simp [Coding.paint,Frame.pad,Frame.left,Ends.wrap,empty,f]
  · rw [gl,gr,mid]
    simp [Coding.paint,Frame.pad,Frame.right,Ends.wrap,Coding.cell,one,f]
  rw [C.visible (Tie.confined f sub) (Tie.guarded hs sub),hs.visible sub,pts,one]
  simp [Frame.visible,Ends.wrap,top,A,f]

end DCH.Unified.Merger.TwoPhaseEngine
