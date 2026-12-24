module

public import DCH.Unified.Merger.MergerInit.Finite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

open Rim

/-- A guard hidden beneath a chain stays beneath its coded copy. We
apply visibility to just the chain and its two hidden guards. -/
theorem hidden_pair {R : Finset Point} {A : List Point} {e : Ends} (C : Tie.Coding R)
    (sub : (Inputs.mk A [e.left,e.right]).points ⊆ R)
    (ok : Tie.Guarded ⟨A,[e.left,e.right]⟩)
    (l : e.left ∈ interior (upperClosure A.toFinset))
    (r : e.right ∈ interior (upperClosure A.toFinset)) :
    ∀ p ∈ [e.left,e.right], C.cell ∅ true p ∈ upperClosure (A.map (C.cell ∅ false)).toFinset := by
  let J := Inputs.mk A [e.left,e.right]
  let K := C.paint ∅ J
  have eq : J.points = e.add A.toFinset := by ext;simp [J,Inputs.points,Ends.add];tauto
  have vis : J.visible = UpperChain A.toFinset := by rw [Inputs.visible,eq,Ends.unchanged l r]
  have inc : (↑(upperVertices K.points) : Set Point) ⊆ ↑K.left.toFinset := by
    intro q m
    have h : q ∈ K.visible := mem_upperChain.mpr m
    rw [show K.visible = _ from C.visible sub ok ∅,vis] at h
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp h
    have mem : p ∈ A := List.mem_toFinset.mp (upperVertices_subset _ (mem_upperChain.mp mp))
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨p,mem,by simp [Tie.Coding.top,Tie.key,Tie.leader,Tie.Coding.cell,mem]⟩
  have cover := upperClosure_mono inc
  rw [upperClosure_upperVertices] at cover
  intro p m
  apply cover
  apply subset_upperClosure
  exact Tie.side_in (I:=K) (d:=true) (List.mem_map_of_mem m)

theorem last_wrap (e : Ends) (L : List Point) (g : Point → Point) :
    endpoint ((e.wrap L).map g) false = some (g e.right) := by
  simp only [endpoint,Ends.wrap,List.map_append,List.map_singleton,List.getLast?_concat,ite_false,Bool.false_eq_true]

theorem no_sides {R : Finset Point} {I : Inputs} {f : Rim.Frame} (hs : f.Suitable R)
    (sub : I.points ⊆ R) (C : Tie.Coding (f.full R)) (d : Bool) (okI : I.Legal) :
    let J := C.paint ∅ (f.pad I)
    sideGate J.left J.right d = [] ∧ sideGate J.right J.left d = [] := by
  let A := (f.pad I).left
  let B := (f.pad I).right
  let J := C.paint ∅ (f.pad I)
  have small : [f.hidden.left,f.hidden.right] ⊆ B := by
    intro x m
    simp [B,Rim.Frame.pad,Rim.Frame.right,Ends.wrap] at m ⊢
    tauto
  have inc := Tie.confined f sub
  have few : (Inputs.mk A [f.hidden.left,f.hidden.right]).points ⊆ f.full R := by
    apply Finset.Subset.trans _ inc
    exact Finset.union_subset_union (Finset.Subset.refl _) (fun _ m => List.mem_toFinset.mpr (small (List.mem_toFinset.mp m)))
  have ok : Tie.Guarded ⟨A,[f.hidden.left,f.hidden.right]⟩ := by
    intro p _ q hq eq
    exact ⟨⟨f.outer.left,Finset.mem_union_left _ (by simp [A,Rim.Frame.pad,Rim.Frame.left,Ends.wrap]),
      by rw [← eq];simp at hq;rcases hq with rfl|rfl;exact hs.d.low;exact hs.d.low.trans hs.d.inner.width⟩,
      f.outer.right,Finset.mem_union_left _ (by simp [A,Rim.Frame.pad,Rim.Frame.left,Ends.wrap]),
      by rw [← eq];simp at hq;rcases hq with rfl|rfl;exact hs.d.inner.width.trans hs.d.high;exact hs.d.high⟩
  have subA := (Rim.Frame.members I).1.trans sub
  have subB := (Rim.Frame.members I).2.trans sub
  have both := hs.d.hidden hs.c hs.three hs.four ((f.inner.mono subA).trans (f.gate.ext _))
  have ea : A.toFinset = f.west I.left.toFinset := (f.sides _).1
  have covered := hidden_pair (A:=A) (e:=f.hidden) C few ok
    (by rw [ea];exact both.1) (by rw [ea];exact both.2)
  have between (p : Point) (mp : p ∈ J.right) :
      (C.cell ∅ false f.outer.left).1 < p.1 ∧ p.1 < (C.cell ∅ false f.outer.right).1 := by
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp mp
    have col := hs.d.inner.bounds (show (f.gate.wrap I.right).toFinset ⊆ f.middle R from by
      rw [Ends.wrapped];exact f.gate.mono (subB.trans (f.inner.ext _))) q m
    have qmem := inc (Tie.side_in (d:=true) m)
    have l := inc (Tie.side_in (d:=false) (show f.outer.left ∈ A by simp [A,Rim.Frame.pad,Rim.Frame.left,Ends.wrap]))
    have r := inc (Tie.side_in (d:=false) (show f.outer.right ∈ A by simp [A,Rim.Frame.pad,Rim.Frame.left,Ends.wrap]))
    exact ⟨C.order _ (Tie.mem_pool.mpr l) _ (Tie.mem_pool.mpr qmem) (hs.d.low.trans_le col.1),
      C.order _ (Tie.mem_pool.mpr qmem) _ (Tie.mem_pool.mpr r) (col.2.trans_lt hs.d.high)⟩
  have canon : J.left = UpperChain J.left.toFinset := (C.legal inc (hs.legal sub okI) ∅).1
  have first : sideHit J.left J.right d = none := by
    cases e : sideHit J.left J.right d with
    | none => rfl
    | some z =>
      obtain ⟨p,hp,_,lt,_⟩ := (sideHit_spec.mp e).2
      have m : p ∈ upperClosure J.left.toFinset := by
        cases d <;> simp only [J,Tie.Coding.paint,Rim.Frame.pad,Rim.Frame.right,last_wrap,Option.some.injEq] at hp

        · rw [← hp];apply covered;simp
        · have eq : C.cell ∅ true f.hidden.left = p := Option.some.inj hp
          rw [← eq];apply covered;simp
      rw [canon] at lt
      exact (lt.not_ge (closure_iff_roof.mp m).2).elim
  have second : sideHit J.right J.left d = none := by
    cases e : sideHit J.right J.left d with
    | none => rfl
    | some z =>
      obtain ⟨p,hp,⟨⟨x,m,l⟩,y,n,r⟩,_,_⟩ := (sideHit_spec.mp e).2
      cases d <;> simp only [J,Tie.Coding.paint,Rim.Frame.pad,Rim.Frame.left,last_wrap,Option.some.injEq] at hp

      · exact (r.not_ge (hp ▸ (between y n).2.le)).elim
      have eq : C.cell ∅ false f.outer.left = p := Option.some.inj hp
      exact (l.not_ge (eq ▸ (between x m).1.le)).elim
  change sideGate J.left J.right d = [] ∧ sideGate J.right J.left d = []
  simp [sideGate,first,second]
end DCH.Unified.Merger.MergerInit
