module

public import DCH.Queries.Machine.Issue
import Mathlib.Tactic

/-! Initialize the caller's private saved registers, including after an
unrelated previous operation has used the same register file. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace
open PointerMachine

def zeros (K T : ℕ) (xs : List (Fin V)) : List (Assignment (Registers K V T)) :=
  xs.map fun i => .constant 0 (slot i)

private theorem zeros_eval {K V T F : ℕ} (xs : List (Fin V)) (s : Mem K V T F) :
    ∃ t, Assignment.execute s (zeros K T xs)=some t ∧ t.base=s.base ∧
      ∀ j, t.reg (slot j) = if j∈xs then .scalar 0 else s.reg (slot j) := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,rfl,fun _ => by simp⟩
  | cons i xs ih =>
    let u := s.put (slot i) (.scalar 0)
    obtain ⟨t,ok,beq,more⟩ := ih u
    have base : u.base=s.base := by
      simp only [u,Store.base,Store.put,Store.mk.injEq,and_true]
      funext j
      exact Function.update_of_ne (leftSlot j i) ..
    refine ⟨t,by simpa [zeros,Assignment.execute,Assignment.eval,u] using ok,beq.trans base,?_⟩
    intro j
    rw [more]
    by_cases same : j=i
    · subst j; simp [u,Store.put]
    · have ne : slot (K:=K) (T:=T) j ≠ slot i := by
        intro eq
        exact same (Fin.castAdd_inj.mp (Fin.natAdd_injective _ _ eq))
      simp [u,Store.put,same,Function.update_of_ne ne]

def zeroWorkspace (K V T F : ℕ) : Routine (Registers K V T) F :=
  Assignment.sequence (io 0) F (zeros K T (List.ofFn (id : Fin V → Fin V)))

theorem initialize_runs (s : Mem K V T F) :
    ∃ t, (zeroWorkspace K V T F).Runs s t (2*V) s.size ∧ t.base=s.base ∧ Typed t (fun _ => 0) := by
  obtain ⟨t,ok,beq,word⟩ := zeros_eval (List.ofFn (id : Fin V → Fin V)) s
  refine ⟨t,?_,beq,?_⟩
  · simpa [zeroWorkspace,zeros] using (Assignment.sequence_runs (io 0) _ ok).1
  · intro j
    simpa using word j

def initializePoint (K T F : ℕ) (dst : Fin B) : Routine (Registers K (B+B) T) F :=
  Routine.seq (io 0) (zeroWorkspace K (B+B) T F) (capture K T F dst)

theorem initializePoint_runs {s : Mem K (B+B) T F} (dst : Fin B) {q : Point} (arg : Argument s.base q) :
    ∃ t, (initializePoint K T F dst).Runs s t (2*(B+B)+5) s.size ∧ t.base=s.base ∧
      Typed t (setPair (fun _ => 0) dst q) := by
  obtain ⟨m,run,eq,typed⟩ := initialize_runs s
  obtain ⟨t,cap,end_,types⟩ := capture_runs dst _ typed (eq ▸ arg)
  have size : m.size=s.size := congrArg (fun w : Memory K F => w.heap.keys.card) eq
  exact ⟨t,(Routine.seq_runs (io 0) run cap).mono (by omega) (by omega),end_.trans eq,types⟩

end DCH.Primal.Physical.Workspace
