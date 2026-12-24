module

public import DCH.Merger.Machine.KeptCall
public import DCH.Merger.Machine.RemoveCall
import Mathlib.Tactic

/-! Caller-owned fields survive the complete non-retaining replacement.
Registration can allocate, retirement can release, and the final report
can allocate fresh nodes. The proof checks liveness at the phase boundaries. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

theorem remove_lifetime {s m : Memory} {I dir l r A B es d p L xs pkt}
    (data : Native.Input s m xs pkt I dir l r A B es d p L) (legal : LegalReplace I d p L)
    (gone : p∉L) (privacy : ∀ z∈xs,z.base∉[dir,l,r]) {r' : CallResult (removeRoutine d).machine.State}
    (ev : (removeRoutine d).evaluates ⟨removeStart d,m.regs,m.heap⟩ r')
    {i : ℕ} (before : i∈m.heap.keys) (after : i∈r'.state.heap.keys) :
    Lifetime.Keeps (removeRoutine d).machine ⟨removeStart d,m.regs,m.heap⟩ i := by
  obtain rfl := data.source.symm
  obtain ⟨n,u,v,ids,old,pre,post,first,done_⟩ := prepare_run data legal gone
  have lives := done_.lifespan
  obtain ⟨part,pt,reg,splice_,heap,root,null,op,_⟩ := done_
  subst p
  let ctx : RemovalModel.Context d s m u I dir l r A B es pre old post xs ids pkt := ⟨data.openInput,part,legal,gone,reg.output⟩
  let st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt := ⟨ctx,splice_,heap,root,null⟩
  obtain ⟨z,call,_,_,keys,_,_,_,_⟩ := st.publish privacy op
  have path := Branch.head SharedExit.code (fun _ => SharedExit.start) first (prepareRemove d).halt
  obtain ⟨res,resEval,_,_,hk,_,_⟩ := Branch.continueCall (ca:=SharedExit.start) (la:=SharedExit.start) (ra:=SharedExit.start)
    (cb:=removeStart d) (lb:=removeStart d) (rb:=removeStart d) (Link.right (prepareRemove d).length)
    (fun j => Branch.switch_right _ _ _ j) path call
  obtain rfl := Program.evaluation_unique resEval ev
  rw [hk,keys] at after
  have beforeExit := (lives i before after).head SharedExit.code (fun _ => SharedExit.start) (prepareRemove d).halt
  have suffix := Lifetime.growCall (a:=SharedExit.code) (ca:=SharedExit.start) (la:=SharedExit.start) (ra:=SharedExit.start) call PhaseCode.sharedExit after
  exact Lifetime.before beforeExit (Lifetime.mapped (Link.right (prepareRemove d).length) (fun j => Branch.switch_right _ _ _ j) suffix)

end DCH.Merger.Physical.TwoSource
