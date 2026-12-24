module

public import DCH.Machine.InterleavedHeap
import Mathlib.Tactic

/-! Lift an entire allocating call through an interleaved frame. The
clock is exactly preserved, the peak increases by the size of the caller
frame, and any addresses kept live through the call keep their identities. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.HeapFrame
open scoped Classical

variable {M : PointerMachine} {frame : Rows M.fields} {f : Names}

theorem interleaved_exec {s t : M.State} {ops states} (run : M.transitions.Execution s ops t states)
    {host : M.State} (start : StateRep f frame s host) (safe : ∀q∈states,ClosedAtAlloc q)
    (fixed : Finset ℕ) (alive : ∀q∈states,fixed⊆q.heap.keys) :
    ∃ g out history,M.transitions.Execution host ops out history ∧ StateRep g frame t out ∧
      (∀a∈fixed,g a=f a) ∧ List.Forall₂ (fun (x y : M.State) => y.heap.keys.card=x.heap.keys.card+frame.keys.card) states history := by
  induction run generalizing f host with
  | refl s => exact ⟨f,host,[host],.refl _,start,fun _ _ => rfl,.cons start.heap.card .nil⟩
  | @stepL s u t pc ops states op tail ih =>
    obtain ⟨g,mid,st,rep,agg⟩ := interleave start op.2 (safe s List.mem_cons_self)
    obtain ⟨k,out,history,walk,finish,keep,sizes⟩ := ih rep (fun q h => safe _ (.tail _ h)) (fun q h => alive _ (.tail _ h))
    exact ⟨k,out,host::history,.stepL ⟨op.1.trans start.pc.symm,st⟩ walk,finish,
      fun a hi => (keep a hi).trans (agg _ (alive s List.mem_cons_self hi)),.cons start.heap.card sizes⟩

private theorem peakShift (c : ℕ) {xs ys : List M.State} (sizes : List.Forall₂ (fun (x y : M.State) => y.heap.keys.card=x.heap.keys.card+c) xs ys)
    (init : ℕ) : ys.foldl (fun high y => max high y.heap.keys.card) (init+c)=xs.foldl (fun high x => max high x.heap.keys.card) init+c := by
  induction sizes generalizing init with
  | nil => rfl
  | @cons a b xs ys one _ ih =>
    simp only [List.foldl_cons,one]
    rw [show max (init+c) (a.heap.keys.card+c)=max init a.heap.keys.card+c by omega,ih]

private theorem wholePeak (c : ℕ) {xs ys : List M.State} (ne : xs≠[]) (sizes : List.Forall₂ (fun (x y : M.State) => y.heap.keys.card=x.heap.keys.card+c) xs ys) :
    ys.foldl (fun high y => max high y.heap.keys.card) 0=xs.foldl (fun high x => max high x.heap.keys.card) 0+c := by
  cases sizes with
  | nil => exact (ne rfl).elim
  | @cons a b xs ys one rest =>
    simp only [List.foldl_cons,Nat.zero_max,one];exact peakShift _ rest _

theorem interleaved_call {s t : M.State} (run : M.Call s t) {host : M.State} (start : StateRep f frame s host)
    (safe : ∀q∈run.states,ClosedAtAlloc q) (fixed : Finset ℕ) (alive : ∀q∈run.states,fixed⊆q.heap.keys) :
    ∃ g out,∃ actual : M.Call host out,StateRep g frame t out ∧ (∀a∈fixed,g a=f a) ∧
      actual.instructions=run.instructions ∧ actual.time=run.time ∧ actual.space=run.space+frame.keys.card := by
  obtain ⟨g,out,history,walk,finish,keep,sizes⟩ := interleaved_exec run.exec start safe fixed alive
  let actual : M.Call host out := ⟨run.instructions,history,walk,finish.pc ▸ run.halted⟩
  exact ⟨g,out,actual,finish,keep,rfl,rfl,wholePeak _ run.exec.ss_ne_nil sizes⟩

end DCH.PointerMachine.HeapFrame
