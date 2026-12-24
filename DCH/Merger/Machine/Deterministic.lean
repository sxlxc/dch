module

public import DCH.Merger.Program
import Mathlib.Tactic

/-! The terminal state, actual instruction count, peak heap and
transferred output are determined by the initial machine state. -/

@[expose] public section
namespace DCH.Merger
open PointerMachine

private theorem exec_unique {M : PointerMachine} {s t : M.State} {ops states}
    (e : M.transitions.Execution s ops t states) (stop : M.code t.pc=.halt) {u : M.State} {ops' states'}
    (e' : M.transitions.Execution s ops' u states') (stop' : M.code u.pc=.halt) :
    t=u ∧ ops=ops' ∧ states=states' := by
  induction e generalizing u ops' states' with
  | refl s =>
    cases e' with
    | refl => exact ⟨rfl,rfl,rfl⟩
    | stepL tr _ =>
      have h := tr.2
      simp [PointerMachine.step,stop] at h
  | @stepL a b c op ops ms tr tail ih =>
    cases e' with
    | refl =>
      have h := tr.2
      simp [PointerMachine.step,stop'] at h
    | @stepL _ next _ op' _ _ tr' sub =>
      obtain rfl : b=next := Option.some.inj (tr.2.symm.trans tr'.2)
      obtain rfl : op=op' := tr.1.trans tr'.1.symm
      obtain ⟨rfl,rfl,rfl⟩ := ih stop sub stop'
      exact ⟨rfl,rfl,rfl⟩

theorem Nodes.unique {P : Program} {h : Heap P} {w ns xs} (a : Nodes P h w ns xs) {ms ys} (b : Nodes P h w ms ys) :
    ns=ms ∧ xs=ys := by
  induction a generalizing ms ys with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | cons live payload _ ih =>
    cases b with
    | cons hit data sub =>
      obtain rfl := Option.some.inj (live.symm.trans hit)
      obtain eq := payload.symm.trans data
      cases eq
      obtain ⟨rfl,rfl⟩ := ih sub
      exact ⟨rfl,rfl⟩

theorem Program.evaluation_unique {P : Program} {s : P.machine.State} {r u : CallResult P.machine.State}
    (a : P.evaluates s r) (b : P.evaluates s u) : r=u := by
  obtain ⟨x,c,⟨ns,first,_,heap⟩,time,space⟩ := a
  obtain ⟨y,d,⟨ms,second,_,heap'⟩,time',space'⟩ := b
  obtain ⟨rfl,ops,states⟩ := exec_unique c.exec c.halted d.exec d.halted
  obtain ⟨rfl,out⟩ := first.unique second
  have t : r.time=u.time := time.trans ((congrArg List.length ops).trans time'.symm)
  have p : r.peak=u.peak := space.trans ((congrArg (fun ms => ms.foldl (fun k (v : P.machine.State) => max k v.heap.keys.card) 0) states).trans space'.symm)
  have state := heap.trans heap'.symm
  cases r; cases u; congr

end DCH.Merger
