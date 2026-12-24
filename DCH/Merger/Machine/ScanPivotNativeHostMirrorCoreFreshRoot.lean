module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDistinct
public import DCH.Merger.Machine.Deterministic
import Mathlib.Tactic

/-! Preserve the directory separation fact through initialization of the visible hull and its hidden bridge fields. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

theorem run_distinct (m : Memory) (I : Inputs) (legal : I.Legal) (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    ∃ r : CallResult program.machine.State, program.evaluates ⟨createStart,m.regs,m.heap⟩ r ∧
      ∃ dir lh rh es, Ready ⟨r.state.reg,r.state.heap⟩ I dir lh rh A B es ∧
        (∀d,headers lh rh d≠dir) := by
  have incA : Alignment.Increasing A := by
    have h : (A.map Cell.point).Pairwise (fun p q => p.1<q.1) := pa ▸ legal.1 ▸ upperChain_increasing _
    simpa only [Alignment.Increasing,List.pairwise_map] using h
  have incB : Alignment.Increasing B := by
    have h : (B.map Cell.point).Pairwise (fun p q => p.1<q.1) := pb ▸ legal.2 ▸ upperChain_increasing _
    simpa only [Alignment.Increasing,List.pairwise_map] using h
  obtain ⟨dir,lh,rh,n,es,init,prep,sz,apart⟩ := prepare_distinct m A B lhs rhs a b nd incA incB
  obtain ⟨r,ev,out,root,post,tm,peak⟩ := finish_run n prep I legal pa pb nd
  have prefix_ := Branch.head finishCode (fun _ => finishStart) init prepare.halt
  obtain ⟨v,done_,report,regs,heap,steps,space⟩ := Branch.continueCall (cb:=createStart) (lb:=createStart) (rb:=createStart)
    (Link.right prepare.length) (fun i => Branch.switch_right _ _ _ i) prefix_ ev
  have hreg : v.state.reg 9=.ptr dir := by rw [regs]; exact root
  have ready := prep.published I legal pa pb nd (⟨v.state.reg,v.state.heap⟩ : Memory) hreg (heap ▸ post)
  exact ⟨v,done_,dir,lh,rh,es,ready,apart⟩

theorem directory_apart (m : Memory) (I : Inputs) (legal : I.Legal) (A B : List Cell)
    (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right)
    {out : CallResult program.machine.State} (run : program.evaluates ⟨createStart,m.regs,m.heap⟩ out)
    {dir l r es} (ready : Ready ⟨out.state.reg,out.state.heap⟩ I dir l r A B es) :
    ∀d,headers l r d≠dir := by
  obtain ⟨v,go,root,left,right,_,post,apart⟩ := run_distinct m I legal A B lhs rhs a b nd pa pb
  obtain rfl := Program.evaluation_unique run go
  obtain rfl := Word.ptr.inj (ready.roots.current.symm.trans post.roots.current)
  intro d
  have same := Word.ptr.inj (Option.some.inj ((ready.directory.header d).symm.trans (post.directory.header d)))
  rw [same]
  exact apart d

end DCH.Merger.Physical.SharedHandle.Creation
