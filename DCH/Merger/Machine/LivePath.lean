module

public import DCH.Merger.Machine.PhaseCode
import Mathlib.Tactic

/-! Address liveness through linked code, including the instant of each
release. This relation certifies a finite instruction path itself. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Lifetime
open PointerMachine AllocationPhase FingerTree.Code FingerTree.Code.Flow Link
open scoped Classical
set_option backward.isDefEq.respectTransparency false

inductive Path (M : PointerMachine) (i : ℕ) : M.State→M.State→Prop
  | stop {s} : i∈s.heap.keys → Path M i s s
  | next {s t u} : i∈s.heap.keys → M.step s=some t → Path M i t u → Path M i s u

variable {M : PointerMachine} {i : ℕ} {s t u : M.State}

theorem Path.first (p : Path M i s t) : i∈s.heap.keys := by cases p <;> assumption

theorem Path.last (p : Path M i s t) : i∈t.heap.keys := by induction p <;> assumption

theorem Path.join (p : Path M i s t) (q : Path M i t u) : Path M i s u := by
  induction p with
  | stop => exact q
  | next h z _ ih => exact .next h z (ih q)

theorem growth {a : Bytecode A} {s t : (withCode a).State} (p : PhaseCode.Pass true a) (run : Trace _ s t k v)
    (start : i∈s.heap.keys) : Path _ i s t := by
  induction run with
  | refl => exact .stop start
  | step st _ ih => exact .next start st (ih (segment st (p _) start))
  | weaken _ _ _ ih => exact ih start

theorem shrink {a : Bytecode A} {s t : (withCode a).State} (p : PhaseCode.Pass false a) (run : Trace _ s t k v)
    (end_ : i∈t.heap.keys) : Path _ i s t := by
  induction run with
  | refl => exact .stop end_
  | step st _ ih => exact .next (segment st (p _) (ih end_).first) st (ih end_)
  | weaken _ _ _ ih => exact ih end_

theorem Path.lift {a : Bytecode A} (b : Bytecode B) (f : Fin A→Fin B) (code : ∀j,a j≠.halt → b (f j)=rename f (a j))
    {s t : (withCode a).State} (p : Path _ i s t) : Path _ i (liftState b f s) (liftState b f t) := by
  induction p with
  | stop live => exact .stop live
  | next live step _ ih => exact .next live (Link.lift_step b f code step) ih

abbrev In (f : Fragment) (i : ℕ) (s t : Memory) := Path (withCode f.code) i ⟨f.first,s.regs,s.heap⟩ ⟨f.last,t.regs,t.heap⟩

theorem Path.head {a : Bytecode A} (b : Bytecode B) (target : Fin A→Fin B) {s t : (withCode a).State}
    (p : Path _ i s t) (stop : a t.pc=.halt) :
    Path _ i (liftState (Branch.switchCode a b target) (left B) s) ⟨right A (target t.pc),t.reg,t.heap⟩ := by
  have entry := p.lift (Branch.switchCode a b target) (left B) (fun j h => by rw [Branch.switch_left];cases e : a j <;> simp_all)
  have zero : (withCode (Branch.switchCode a b target)).step (liftState _ (left B) t)=some ⟨right A (target t.pc),t.reg,t.heap⟩ := by
    simp [PointerMachine.step,withCode,liftState,stop]
  exact entry.join (.next p.last zero (.stop p.last))

theorem seq {a b : Fragment} {s m t : Memory} (p : In a i s m) (q : In b i m t) : In (a.seq b) i s t :=
  (p.head b.code (fun _ => b.first) a.halt).join (q.lift _ (right a.length) (fun _ _ => Link.right_code ..))

theorem live {s t : M.State} (p : Path M i s t) (halt : M.code t.pc=.halt) {q ops xs} (run : M.transitions.Execution s ops q xs)
    (done_ : M.code q.pc=.halt) : ∀z∈xs,i∈z.heap.keys := by
  induction p generalizing q ops xs with
  | stop start =>
    cases run with
    | refl => simpa using start
    | stepL tr _ => have bad := tr.2;simp [PointerMachine.step,halt] at bad
  | @next s t u start st _ ih =>
    cases run with
    | refl => simp [PointerMachine.step,done_] at st
    | stepL tr tail =>
      obtain rfl := Option.some.inj (st.symm.trans tr.2)
      intro z hz;rcases List.mem_cons.mp hz with rfl|mem
      · exact start
      · exact ih halt tail done_ z mem

end DCH.Merger.Physical.Lifetime
