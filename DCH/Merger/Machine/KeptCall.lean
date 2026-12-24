module

public import DCH.Merger.Machine.EditPhases
public import DCH.Merger.Machine.WideMerger
import Mathlib.Tactic

/-! Transfer lifetime certificates through complete public calls and
through relocation of entry labels into their host program. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Lifetime
open PointerMachine AllocationPhase RecordFields FingerTree.Code FingerTree.Code.Flow Link
open scoped Classical
set_option backward.isDefEq.respectTransparency false

abbrev Keeps (M : PointerMachine) (s : M.State) (i : ℕ) := ∃t,M.code t.pc=.halt ∧ Path M i s t

theorem growCall {a : Bytecode A} {ca la ra} {s r} (ev : (Branch.native a ca la ra).evaluates s r)
    (ok : PhaseCode.Pass true a) {i : ℕ} (hi : i∈s.heap.keys) : Keeps (withCode a) s i := by
  obtain ⟨t,c,_⟩ := ev
  exact ⟨t,c.halted,growth ok (Branch.trace_call c) hi⟩

private theorem released {P : Program} (h : Heap P) (xs : List ℕ) :
    (xs.foldl (fun h a => h.erase a) h).keys⊆h.keys := by
  induction xs generalizing h with
  | nil => exact Finset.Subset.refl _
  | cons i xs ih => exact (ih (h.erase i)).trans fun _ hi => (Finmap.mem_erase.mp hi).2

theorem dropCall {a : Bytecode A} {ca la ra} {s r} (ev : (Branch.native a ca la ra).evaluates s r)
    (ok : PhaseCode.Pass false a) {i : ℕ} (hi : i∈r.state.heap.keys) : Keeps (withCode a) s i := by
  obtain ⟨t,c,⟨xs,_,_,after⟩,_⟩ := ev
  rw [after] at hi
  exact ⟨t,c.halted,shrink ok (Branch.trace_call c) (released (P:=Branch.native a ca la ra) t.heap xs hi)⟩

theorem mapped {a : Bytecode A} {b : Bytecode B} (f : Fin A→Fin B) (source : ∀j,b (f j)=rename f (a j))
    {s : (withCode a).State} {i : ℕ} (travel : Keeps (withCode a) s i) : Keeps (withCode b) (liftState b f s) i := by
  obtain ⟨t,end_,path⟩ := travel
  exact ⟨liftState b f t,(source t.pc).trans (congrArg (rename f) end_),path.lift b f (fun j _ => source j)⟩

theorem before {M : PointerMachine} {s t : M.State} {i : ℕ} (p : Path M i s t) (ends : Keeps M t i) : Keeps M s i := by
  obtain ⟨q,halt,path⟩ := ends;exact ⟨q,halt,p.join path⟩

theorem fields {P : Program} {s : P.machine.State} {r : CallResult P.machine.State} (ev : P.evaluates s r) (e : Extra K)
    (lifetime : ∀i∈s.heap.keys,i∈r.state.heap.keys → Keeps P.machine s i) :
    ∃ next,(Wide.program P K).evaluates (state e s) (Wide.result P next r) ∧
      ∀i∈s.heap.keys,i∈r.state.heap.keys → next i=e i := by
  obtain ⟨next,eval_,t,run,_,protect⟩ := Wide.evaluates _ ev e
  refine ⟨next,eval_,fun i has old_ => ?_⟩
  obtain ⟨_,halt,path⟩ := lifetime i has old_
  exact protect i (live path halt run.exec run.halted)

end DCH.Merger.Physical.Lifetime
