module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentPush
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
open scoped Classical

def attach : Step R_tp 10 := .seqList [
  .write (slot (arg 2)) 1 (slot (arg 3)),
  .copy (slot (arg 2)) (slot (arg 3)), .clear (slot (arg 2))]

/-- Only a suffix is deferred. The saved successor is the first site
outside the residual interval, including after any splits of that interval. -/
def commit : Machine := ifEq (slot (arg 2)) (slot (arg 9)) (.skip _ _)
  (.seq (port 27) (rRead (slot (arg 2)) 1 (port 1))
    (ifEq (port 0) (port 1) (attach.toRoutine (port 27)) (.skip _ _)))

variable {s : State} {d : BoundRec} {k n : ℕ} {w : Word}

theorem commit_empty (blank : saved s (arg 2) = .nil) (zero : saved s (arg 9) = .nil) :
    commit.Runs s s 1 s.size :=
  (ifEq_true (show s.reg (slot (arg 2)) = s.reg (slot (arg 9)) from blank.trans zero.symm)
    (Routine.skip_runs _)).mono le_rfl (max_le le_rfl le_rfl)

def checked (s : State) (w : Word) := s.put (port 1) w

theorem commit_pending (cur : saved s (arg 2) = .ptr n) (zero : saved s (arg 9) = .nil)
    (row : s.heap.lookup n = some (half true d k n w)) (more : s.reg (port 0) ≠ w) :
    commit.Runs s (checked s w) 4 s.size ∧ saved (checked s w) = saved s ∧
    (checked s w).reg (port 0) = s.reg (port 0) := by
  have ne : s.reg (slot (arg 2)) ≠ s.reg (slot (arg 9)) := by
    change saved s (arg 2) ≠ saved s (arg 9)
    rw [cur,zero];simp
  have test : (checked s w).reg (port 0) ≠ (checked s w).reg (port 1) := by
    simp +decide [checked,Store.put,more]
  have one := rRead_runs s (slot (arg 2)) 1 (port 1) cur row
  have step := ifEq_false (P:=attach.toRoutine (port 27)) test (Routine.skip_runs _)
  refine ⟨(ifEq_false (P:=.skip _ _) ne (Routine.seq_runs (port 27) one step)).mono le_rfl
    (by change max s.size (max s.size (max s.size s.size)) ≤ _;omega),?_,?_⟩
  · funext i;exact Function.update_of_ne (apart _ _) ..
  simp +decide [checked,Store.put]

theorem commit_runs (cur : saved s (arg 2) = .ptr n) (zero : saved s (arg 9) = .nil)
    (row : s.heap.lookup n = some (half true d k n w)) (done : s.reg (port 0) = w) :
    ∃ t, commit.Runs s t 9 s.size ∧ t.reg (port 0) = w ∧
      t.heap = s.heap.insert n (half true d k n (saved s (arg 3))) ∧
      saved t = Function.update (Function.update (saved s) (arg 3) (.ptr n)) (arg 2) .nil := by
  let u := checked s w
  let t : State := ⟨((u.put (slot (arg 3)) (.ptr n)).put (slot (arg 2)) .nil).reg,
    s.heap.insert n (half true d k n (saved s (arg 3)))⟩
  have ne : s.reg (slot (arg 2)) ≠ s.reg (slot (arg 9)) := by
    change saved s (arg 2) ≠ saved s (arg 9)
    rw [cur,zero];simp
  have test : u.reg (port 0) = u.reg (port 1) := by simp +decide [u,checked,Store.put,done]
  have one := rRead_runs s (slot (arg 2)) 1 (port 1) cur row
  change s.reg (slot (arg 2)) = _ at cur
  have diff : slot (arg 2) ≠ slot (arg 3) := by
    intro e;exact (by decide : (2:ℕ) ≠ 3) (Nat.add_left_cancel (congrArg Fin.val e))
  have ev : attach.exec u = some t := by
    simp [attach,Step.seqList,Step.exec,u,checked,Store.put,apart,cur,row,t]
    congr 1;funext i;fin_cases i <;> rfl
  have step := ifEq_true (Q:=.skip _ _) test (Step.sound _ (port 27) ev).1
  refine ⟨t,(ifEq_false (P:=.skip _ _) ne (Routine.seq_runs (port 27) one step)).mono le_rfl
    (by change max s.size (max s.size (max s.size s.size)) ≤ _;omega),?_,rfl,?_⟩
  · simp +decide [t,u,checked,Store.put,done]
  funext i
  have sep {j : Fin R_core} (h : i ≠ j) : slot i ≠ slot j :=
    fun e => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  by_cases a : i = arg 2
  · subst i;rw [Function.update_self];exact Function.update_self ..
  rw [Function.update_of_ne a]
  by_cases b : i = arg 3
  · subst i;rw [Function.update_self];exact (Function.update_of_ne diff.symm ..).trans (Function.update_self ..)
  rw [Function.update_of_ne b]
  change t.reg (slot i) = s.reg (slot i)
  simp [t,u,checked,Store.put,sep a,sep b,apart]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
