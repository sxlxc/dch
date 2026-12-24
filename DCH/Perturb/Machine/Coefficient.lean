module

public import DCH.Perturb.Expression
public import DCH.Machine.Assignments
import Mathlib.Tactic

/-! Native coefficient collection for a sparse infinitesimal predicate.
The list of term slots is fixed in the code. The exponents and real
coefficients are loaded scalar operands and may repeat or cancel. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical
open PointerMachine
open scoped Classical

abbrev width (N : ℕ) := 4+(N+N)
abbrev Reg (N : ℕ) := Fin (width N)
def tmp (N : ℕ) (i : Fin 4) : Reg N := Fin.castAdd (N+N) i
def expSlot (i : Fin N) : Reg N := Fin.natAdd 4 (Fin.castAdd N i)
def coeffSlot (i : Fin N) : Reg N := Fin.natAdd 4 (Fin.natAdd N i)
@[simp] theorem tmp_inj (N : ℕ) {i j : Fin 4} : tmp N i=tmp N j ↔ i=j := by simp [tmp]
@[simp] theorem exp_ne (i : Fin N) (j : Fin 4) : expSlot i≠tmp N j := by
  intro eq; have h := congrArg Fin.val eq; simp [expSlot,tmp] at h;omega
@[simp] theorem coeff_ne (i : Fin N) (j : Fin 4) : coeffSlot i≠tmp N j := by
  intro eq; have h := congrArg Fin.val eq; simp [coeffSlot,tmp] at h;omega

structure Loaded (data : Fin N→Term) (s : Store (width N) F) : Prop where
  power : ∀ i,s.reg (expSlot i)=.scalar (data i).1
  scalar : ∀ i,s.reg (coeffSlot i)=.scalar (data i).2

theorem Loaded.update {data : Fin N→Term} {s : Store (width N) F} (h : Loaded data s) (j : Fin 4) (w : Word) :
    Loaded data (s.put (tmp N j) w) := ⟨fun i => by simp [Store.put,Function.update,h.power],fun i => by simp [Store.put,Function.update,h.scalar]⟩

/-- Scratch 0 is the scalar zero, 1 is the coefficient under
accumulation and 2/3 hold the best exponent and coefficient. -/
def contribute (k i : Fin N) (F : ℕ) : Routine (width N) F :=
  Routine.branch (.equal (expSlot i) (expSlot k))
    ((Assignment.arithmetic .add (coeffSlot i) (tmp N 1) (tmp N 1)).routine F) (Routine.skip _ _)

def addIf (c : ℝ) (a b : Term) := if a.1=b.1 then a.2+c else c

theorem contribute_runs (k i : Fin N) (data : Fin N→Term) (s : Store (width N) F) (h : Loaded data s) (c : ℝ)
    (init : s.reg (tmp N 1)=.scalar c) :
    (contribute k i F).Runs s (s.put (tmp N 1) (.scalar (addIf c (data i) (data k)))) 2 s.size := by
  by_cases eq : (data i).1=(data k).1
  · have test : (Comparison.equal (expSlot i) (expSlot k)).target s=some true := by simp [Comparison.target,h.power,eq]
    have step : (Assignment.arithmetic .add (coeffSlot i) (tmp N 1) (tmp N 1)).eval s=
        some (s.put (tmp N 1) (.scalar (addIf c (data i) (data k)))) := by simp [Assignment.eval,h.scalar,init,Arithmetic.eval,addIf,eq]
    exact (show (contribute k i F).Runs s _ _ _ from Routine.branch_runs test (by simpa using Assignment.runs step)).mono (by decide) (by simp)
  · have test : (Comparison.equal (expSlot i) (expSlot k)).target s=some false := by simp [Comparison.target,h.power,eq]
    have identity : s.put (tmp N 1) (.scalar (addIf c (data i) (data k)))=s := by simp [addIf,eq,←init,Store.put]
    rw [identity]
    exact (show (contribute k i F).Runs s s _ _ from Routine.branch_runs test (by simpa using Routine.skip_runs s)).mono (by decide) (by simp)

def coefficients (k : Fin N) (F : ℕ) : List (Fin N) → Routine (width N) F
  | [] => (Assignment.constant 0 (tmp N 1)).routine F
  | i::xs => Routine.seq (tmp N 0) (coefficients k F xs) (contribute k i F)

theorem coefficients_run (k : Fin N) (xs : List (Fin N)) (data : Fin N→Term) (s : Store (width N) F) (h : Loaded data s) :
    let c := (coefficient (data k).1 (xs.map data)).ret
    (coefficients k F xs).Runs s (s.put (tmp N 1) (.scalar c)) (3*xs.length+1) s.size := by
  induction xs with
  | nil => exact Assignment.runs rfl
  | cons i xs ih =>
    let c := (coefficient (data k).1 (xs.map data)).ret
    let t := s.put (tmp N 1) (.scalar c)
    have typed : t.reg (tmp N 1)=.scalar c := by simp [t,Store.put]
    have step := contribute_runs k i data t (h.update _ _) c typed
    have walk := Routine.seq_runs (tmp N 0) ih step
    have val : (coefficient (data k).1 ((i::xs).map data)).ret=addIf c (data i) (data k) := by
      by_cases eq : (data i).1=(data k).1 <;> simp [coefficient,Cslib.Algorithms.Lean.TimeM.ret_bind,addIf,eq,c]
    have sz : t.size=s.size := rfl
    simp only [sz,max_self] at walk
    rw [val]
    simpa [coefficients,t,Store.put,Function.update_idem,Nat.mul_add,Nat.add_assoc] using walk

end DCH.Perturb.Sparse.Physical
