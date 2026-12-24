module

public import DCH.Unified.Merger.CertRefine.Packets
public import DCH.Merger.Machine.UnionScan
public import DCH.Machine.StableFields
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.ScanSafety
open PointerMachine HeapFrame DCH.Merger.Physical FingerTree.Code FingerTree.Code.Flow
open scoped Classical

def core : Routine 10 9 where
  labels := (withCode UnionScan.text_).labels
  first := Link.left _ (entry MergeMachine.blocks 0)
  code := UnionScan.text_

/-- Registers 0 through 3 only follow shell links. Other registers can
hold base pointers or data and cannot supply writes. -/
def safe {L : Type} : Instruction (Fin 10) (Fin 9) L → Bool
  | .alloc .. | .release .. => false
  | .copy a b _ => decide (b.val < 4 → a.val < 4)
  | .read a f b _ => decide (b.val < 4 → a.val < 4 ∧ (f = 1 ∨ f = 5 ∨ f = 6))
  | .write a f b _ => decide (a.val < 4 ∧ b.val < 4 ∧ (f = 5 ∨ f = 6))
  | _ => true

private theorem blocks_safe {B : Type} [Fintype B] (bs : B → Block B)
    (ok : ∀ b, (bs b).ops.all (fun op => safe (op.instr ())) = true)
    (pc : Label bs) : safe (instruction bs pc) = true := by
  unfold instruction codeAt
  split
  · rename_i h
    have good := List.all_eq_true.mp (ok _) _ (List.getElem_mem h)
    have transport {L : Type} (k : L) (o : Op) : safe (o.instr ()) = true → safe (o.instr k) = true := by
      cases o <;> exact id
    exact transport _ _ good
  · generalize (bs _).jump = j
    cases j <;> rfl

theorem core_safe (pc : Fin core.labels) : safe (core.code pc) = true := by
  change safe (UnionScan.text_ pc) = true
  refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · have h := blocks_safe MergeMachine.blocks (by intro b; fin_cases b <;> rfl) i
    change safe (Link.thenCode UnionScan.mergeCode UnionScan.scanCode _
      (Link.left _ i)) = true
    rw [Link.left_code]
    change safe (UnionScan.mergeCode i) = true at h
    cases op : UnionScan.mergeCode i <;> rw [op] at h <;> exact h
  · have h := blocks_safe ScanMachine.blocks (by intro b; fin_cases b <;> rfl) i
    change safe (Link.thenCode UnionScan.mergeCode UnionScan.scanCode _
      (Link.right _ i)) = true
    rw [Link.right_code]
    change safe (UnionScan.scanCode i) = true at h
    cases op : UnionScan.scanCode i <;> rw [op] at h <;> exact h

theorem stable : RecordFields.Stable core := by
  intro pc
  have h := core_safe pc
  cases op : core.code pc <;> simp [RecordFields.Allowed]; simp [op,safe] at h

def Ref (D : Finset ℕ) (w : Word) := ∀ a, w = .ptr a → a ∈ D

def Links (D : Finset ℕ) (h : Rows 9) :=
  ∀ i ∈ D, ∀ r, h.lookup i = some r → ∀ f, f = 1 ∨ f = 5 ∨ f = 6 → Ref D (r f)

def Regs (D : Finset ℕ) (v : Fin 10 → Word) :=
  ∀ i : Fin 10, i.val < 4 → Ref D (v i)

private theorem put {D : Finset ℕ} {v : Fin 10 → Word} (ok : Regs D v)
    (d : Fin 10) (w : Word) (hw : d.val < 4 → Ref D w) :
    Regs D (Function.update v d w) := by
  intro i hi
  by_cases e : i = d
  · subst i; simpa using hw hi
  · rw [Function.update_of_ne e]; exact ok i hi

private theorem one {D : Finset ℕ} {s t : core.machine.State}
    (run : core.machine.step s = some t) (regs : Regs D s.reg) (links : Links D s.heap) :
    Regs D t.reg ∧ Links D t.heap := by
  have ok := core_safe s.pc
  cases op : core.code s.pc with
  | alloc | release => simp only [op,safe,Bool.false_eq_true] at ok
  | halt => simp [PointerMachine.step,Routine.machine,op] at run
  | clear d k | constant _ d k =>
    simp [PointerMachine.step,Routine.machine,op] at run
    subst t; exact ⟨put regs _ _ (by simp [Ref]),links⟩
  | copy a b k =>
    simp [PointerMachine.step,Routine.machine,op] at run
    simp only [op,safe,decide_eq_true_eq] at ok
    subst t; exact ⟨put regs _ _ (fun h => regs a (ok h)),links⟩
  | arithmetic ar x y d k =>
    cases hx : s.reg x <;> cases hy : s.reg y <;>
      simp [PointerMachine.step,Routine.machine,op,hx,hy] at run
    subst t; exact ⟨put regs _ _ (by simp [Ref]),links⟩
  | equal =>
    simp [PointerMachine.step,Routine.machine,op] at run
    subst t; exact ⟨regs,links⟩
  | less x y a b =>
    cases hx : s.reg x <;> cases hy : s.reg y <;>
      simp [PointerMachine.step,Routine.machine,op,hx,hy] at run
    subst t; exact ⟨regs,links⟩
  | read a f b k | write a f b k =>
    cases ha : s.reg a <;> simp [PointerMachine.step,Routine.machine,op,ha] at run
    rename_i i
    cases rd : s.heap.lookup i <;> simp [rd] at run
    rename_i r
    simp only [op,safe,decide_eq_true_eq] at ok
    subst t
    first
      | exact ⟨put regs b (r f) (fun h =>
          links i (regs a (ok h).1 i ha) r rd f (ok h).2),links⟩
      | refine ⟨regs,?_⟩
        intro j hj q l g hg
        change (s.heap.insert i (Function.update r f (s.reg b))).lookup j = some q at l
        by_cases e : j = i
        · subst j
          rw [Finmap.lookup_insert] at l
          obtain rfl := Option.some.inj l
          by_cases h : g = f
          · subst g; simpa using regs b ok.2.1
          rw [Function.update_of_ne h]; exact links _ hj _ rd _ hg
        rw [Finmap.lookup_insert_of_ne _ e] at l
        exact links _ hj _ l _ hg

theorem preserve {D : Finset ℕ} {s t : Store 10 9} {k p}
    (run : core.Runs s t k p) (regs : Regs D s.reg) (links : Links D s.heap) :
    Links D t.heap := by
  have go {a b : core.machine.State} {n c} (tr : Trace core.machine a b n c)
      (r : Regs D a.reg) (l : Links D a.heap) : Links D b.heap := by
    induction tr with
    | refl => exact l
    | step st _ ih => exact ih (one st r l).1 (one st r l).2
    | weaken _ _ _ ih => exact ih r l
  obtain ⟨_,_,tr⟩ := run
  exact go tr regs links

end DCH.Unified.Merger.CertRefine.ScanSafety
