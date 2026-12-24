module

public import DCH.Machine.RecordCall
import Mathlib.Tactic

/-! Straight phases of a program that only allocate or only release
records. A surviving input key is live at every observation during an
allocating phase, as is a final key throughout a releasing phase. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.AllocationPhase
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def allowed (growth : Bool) : Instruction R F L → Bool
  | .release .. => !growth
  | .alloc .. => growth
  | _ => true

def ordered (growth : Bool) (a b : Finset ℕ) := if growth then a⊆b else b⊆a

theorem segment {M : PointerMachine} {s t : M.State} {growth : Bool} (run : M.step s=some t)
    (pass : allowed growth (M.code s.pc)) : ordered growth s.heap.keys t.heap.keys := by
  cases op : M.code s.pc with
  | halt => simp [step,op] at run
  | clear r n | constant v r n | copy a r n | equal a b x y =>
    simp [step,op] at run;subst t;cases growth <;> exact Finset.Subset.refl _
  | arithmetic o a b c n | less a b l r =>
    cases ha : s.reg a <;> cases hb : s.reg b <;> simp [step,op,ha,hb] at run
    subst t;cases growth <;> exact Finset.Subset.refl _
  | alloc r n =>
    simp [op,allowed] at pass;subst growth;simp [step,op] at run;subst t
    intro i h;exact Finmap.mem_insert.mpr (.inr h)
  | release r n =>
    simp [op,allowed] at pass;subst growth
    cases q : s.reg r <;> simp [step,op,q] at run
    rename_i a
    by_cases ok : a∈s.heap
    · simp [ok] at run;subst t;exact fun _ h => (Finmap.mem_erase.mp h).2
    · simp [ok] at run
  | read r f dst n | write r f src n =>
    cases q : s.reg r <;> simp [step,op,q] at run
    rename_i a
    cases lk : s.heap.lookup a <;> simp [lk] at run
    subst t
    first
    | cases growth <;> exact Finset.Subset.refl _
    | have key := Finmap.mem_of_lookup_eq_some lk
      cases growth with
      | true => exact fun i h => Finmap.mem_insert.mpr (.inr h)
      | false => intro i hi;rcases Finmap.mem_insert.mp hi with rfl|h;exact key;exact h

theorem throughout {M : PointerMachine} {s t : M.State} {ops xs} (run : M.transitions.Execution s ops t xs)
    {growth : Bool} (code : ∀i,allowed growth (M.code i)) :
    ∀q∈xs,ordered growth s.heap.keys q.heap.keys ∧ ordered growth q.heap.keys t.heap.keys := by
  induction run with
  | refl s => intro q h;obtain rfl := List.mem_singleton.mp h;cases growth <;> exact ⟨Finset.Subset.refl _,Finset.Subset.refl _⟩
  | @stepL a b t o os ss tr tail ih =>
    have pair := segment tr.2 (code a.pc)
    have e := ih b (tail.head ▸ List.head_mem tail.ss_ne_nil)
    intro q h;rcases List.mem_cons.mp h with rfl|hz
    · cases growth with
      | false => exact ⟨Finset.Subset.refl _,e.2.trans pair⟩
      | true => exact ⟨Finset.Subset.refl _,pair.trans e.2⟩
    · obtain ⟨left,right⟩ := ih _ hz
      cases growth with
      | false => exact ⟨left.trans pair,right⟩
      | true => exact ⟨pair.trans left,right⟩

end DCH.PointerMachine.AllocationPhase
