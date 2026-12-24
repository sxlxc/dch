module

public import DCH.Merger.Machine.TwoSourceCode
import Mathlib.Tactic

/-! Public creation on the combined program, with all identities and
complexity bounds inherited from its physical creation entry. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem create (I : Inputs) (legal : I.Legal) (reuse : Point → Option ℕ) :
    let a := program.marshal program.blank I.left
    let b := program.marshalUsing a.state reuse I.right
    let st := program.start b.state program.createLabel a.head b.head
    (∀ p∈I.right, ∀ addr, reuse p=some addr → (p,addr)∈a.bases) →
    (∃ r, program.evaluates st r) ∧ ∀ r, program.evaluates st r →
      ∃ loc bases, Native.Rep r.state I loc bases ∧
        (∀ p i, (p,i)∈a.bases → bases false p=i) ∧ (∀ p i, (p,i)∈b.bases → bases true p=i) ∧
        r.output=I.visible.map loc.locate ∧ r.time≤112*(I.left.length+I.right.length)+94 ∧
        r.peak≤4*(I.left.length+I.right.length)+3 ∧ r.state.heap.keys.card≤3*(I.left.length+I.right.length)+3 := by
  dsimp only; intro allowed
  let small := Creation.program
  let aa := small.marshal small.blank I.left
  let bb := small.marshalUsing aa.state reuse I.right
  let a := program.marshal program.blank I.left
  let b := program.marshalUsing a.state reuse I.right
  have leftMem := Native.same_marshal (a:=createCode) (ca:=createStart) (la:=createStart) (ra:=createStart)
    (b:=code) (cb:=start) (lb:=left) (rb:=right) (s:=small.blank) (t:=program.blank) rfl (fun _ => none) I.left
  obtain ⟨old,newHead,basesL⟩ := leftMem
  change Native.memory aa.state=Native.memory a.state at old
  change aa.head=a.head at newHead
  change aa.bases=a.bases at basesL
  obtain ⟨both,tailHead,basesR⟩ := Native.same_marshal (ca:=createStart) (la:=createStart) (ra:=createStart)
    (cb:=start) (lb:=left) (rb:=right) old reuse I.right
  change Native.memory bb.state=Native.memory b.state at both
  change bb.head=b.head at tailHead
  change bb.bases=b.bases at basesR
  obtain ⟨⟨v,go⟩,post⟩ := Creation.create I legal reuse (fun p hp i eq => basesL ▸ allowed p hp i eq)
  obtain ⟨loc,bs,vrep,idL,idR,out,tm,pk,size⟩ := post v go
  obtain ⟨r,call,ro,rr,rh,rt,rp⟩ := Branch.transport (ca:=createStart) (la:=createStart) (ra:=createStart)
    (cb:=start) (lb:=left) (rb:=right) createAt code_create go
  have initial : Link.liftState code createAt (small.start bb.state small.createLabel aa.head bb.head)=
      program.start b.state program.createLabel a.head b.head := by
    obtain ⟨reg,heap⟩ := Memory.mk.inj both
    change (⟨start,Function.update (Function.update (show Fin 10 → Word from bb.state.reg) 0 aa.head) 1 bb.head,bb.state.heap⟩ : (withCode code).State)=
      ⟨start,Function.update (Function.update (show Fin 10 → Word from b.state.reg) 0 a.head) 1 b.head,b.state.heap⟩
    rw [reg,heap,newHead,tailHead]
  rw [initial] at call
  refine ⟨⟨r,call⟩,fun u exec => ?_⟩
  obtain rfl := Program.evaluation_unique call exec
  exact ⟨loc,bs,Native.change_state rr.symm rh.symm (Native.Rep.creation.mpr vrep),basesL ▸ idL,basesR ▸ idR,
    ro.trans out,rt.trans tm,rp.trans pk,rh ▸ size⟩

end DCH.Merger.Physical.TwoSource
