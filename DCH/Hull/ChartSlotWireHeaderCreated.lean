module

public import DCH.Hull.ChartSlotWireHeaderPrepared
public import DCH.JoinDelete.MergerOutput
public import DCH.Merger.Machine.Deterministic
public import DCH.Merger.Machine.IndexedState
import Mathlib.Tactic

/-! Recover the initialized private header fields from the original deterministic creation call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation.Reset
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

theorem created_blank {h : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    (ready : Ready h I dir l r A B es)
    (actual : JoinDelete.Physical.MergerOutput.Created h I (locate es) A B) :
    FingerTree.Code.read h.heap dir 2=some .nil ∧
    ∀i∈[dir,l,r], FingerTree.Code.read h.heap i 0=some .nil := by
  obtain ⟨m,res,lhs,rhs,a,b,executed,_,rfl⟩ := actual
  have incA : Alignment.Increasing A := ready.order false
  have incB : Alignment.Increasing B := ready.order true
  obtain ⟨dir',lh,rh,n,es',init,prep,_⟩ := prepare_framed m A B lhs rhs a b ready.shells incA incB
  have blank := prepare_blank lhs rhs a b ready.shells incA incB init prep
  obtain ⟨r₁,ev,out,root,post,tm,peak⟩ := finish_run n prep I ready.legal ready.left ready.right ready.shells
  have prefix_ := Branch.head finishCode (fun _ => finishStart) init prepare.halt
  obtain ⟨v,done_,report,regs,heap,steps,space⟩ := Branch.continueCall (cb:=createStart) (lb:=createStart) (rb:=createStart)
    (Link.right prepare.length) (fun i => Branch.switch_right _ _ _ i) prefix_ ev
  have same : res=v := Merger.Program.evaluation_unique executed done_
  subst res
  have hreg : v.state.reg 9=.ptr dir' := by rw [regs]; exact root
  have issued := prep.published I ready.legal ready.left ready.right ready.shells
    (⟨v.state.reg,v.state.heap⟩ : Memory) hreg (heap ▸ post)
  have dirEq : dir=dir' := Word.ptr.inj (ready.roots.current.symm.trans issued.roots.current)
  subst dir'
  have eqL : l=lh := Word.ptr.inj (Option.some.inj (ready.roots.leftHeader.symm.trans issued.roots.leftHeader))
  have eqR : r=rh := Word.ptr.inj (Option.some.inj (ready.roots.rightHeader.symm.trans issued.roots.rightHeader))
  subst lh rh
  suffices keep : ∀i∈[dir,l,r],∀f,FingerTree.Code.read v.state.heap i f=FingerTree.Code.read n.heap i f by
    exact ⟨(keep _ (by simp) 2).trans blank.1,fun i hi => (keep i hi 0).trans (blank.2 _ hi)⟩
  intro i hi f
  have off : i∉addresses A B := fun h => prep.reserved hi (List.mem_append_left _ h)
  have miss : i∉I.visible.map (locate es') := by
    intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have mem : q∈(A++B).map Cell.point := by
      rw [List.map_append,issued.left,issued.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp (upperVertices_subset _ (mem_upperChain.mp hq))).imp List.mem_toFinset.mp List.mem_toFinset.mp)
    obtain ⟨hl,hr,hd⟩ := issued.indexed.privateHeaders _ mem
    simp [hd,hl,hr] at hi
  rw [heap]
  exact post.outside _ off miss f

end DCH.Merger.Physical.SharedHandle.Creation.Reset
