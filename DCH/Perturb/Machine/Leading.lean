module

public import DCH.Perturb.Machine.Coefficient
import Mathlib.Tactic

/-! Finite pointer-machine control for selecting the least exponent whose
collected coefficient is nonzero. A zero best coefficient denotes an empty
selection. Equal exponents and exact cancellation are both allowed. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical
open PointerMachine
open scoped Classical

def Best (s : Store (width N) F) : Option Term → Prop
  | none => s.reg (tmp N 3)=.scalar 0
  | some t => s.reg (tmp N 2)=.scalar t.1 ∧ s.reg (tmp N 3)=.scalar t.2 ∧ t.2 ≠ 0

theorem Best.put_one {s : Store (width N) F} {b : Option Term} (h : Best s b) (w : Word) :
    Best (s.put (tmp N 1) w) b := by
  cases b <;> simpa [Best,Store.put,Function.update] using h

theorem yes {c : Comparison R} {P Q : Routine R F} {s t : Store R F} {k : ℕ}
    (test : c.target s=some true) (run : P.Runs s t k s.size) :
    (Routine.branch c P Q).Runs s t (k+1) s.size := by
  exact (Routine.branch_runs (P:=P) (Q:=Q) (k:=k) (peak:=s.size) test (by simpa using run)).mono le_rfl (max_le le_rfl le_rfl)

theorem no {c : Comparison R} {P Q : Routine R F} {s t : Store R F} {k : ℕ}
    (test : c.target s=some false) (run : Q.Runs s t k s.size) :
    (Routine.branch c P Q).Runs s t (k+1) s.size := by
  exact (Routine.branch_runs (P:=P) (Q:=Q) (k:=k) (peak:=s.size) test (by simpa using run)).mono le_rfl (max_le le_rfl le_rfl)

def install (i : Fin N) (F : ℕ) : Routine (width N) F :=
  Assignment.sequence (tmp N 0) F [.copy (expSlot i) (tmp N 2),.copy (tmp N 1) (tmp N 3)]

def candidate (i : Fin N) (F : ℕ) : Routine (width N) F :=
  Routine.branch (.equal (tmp N 1) (tmp N 0)) (Routine.skip _ _)
    (Routine.branch (.equal (tmp N 3) (tmp N 0)) (install i F)
      (Routine.branch (.less (tmp N 2) (expSlot i)) (Routine.skip _ _) (install i F)))

theorem candidate_run (i : Fin N) (data : Fin N→Term) (s : Store (width N) F) (ld : Loaded data s)
    (zero : s.reg (tmp N 0)=.scalar 0) (c : ℝ) (cur : s.reg (tmp N 1)=.scalar c)
    (b : Option Term) (prev : Best s b) :
    ∃ t, (candidate i F).Runs s t 7 s.size ∧ t.heap=s.heap ∧ Loaded data t ∧
      t.reg (tmp N 0)=.scalar 0 ∧ Best t (if c=0 then b else consider ((data i).1,c) b) := by
  let t := (s.put (tmp N 2) (.scalar (data i).1)).put (tmp N 3) (.scalar c)
  have ins : (install i F).Runs s t 4 s.size := by
    apply (Assignment.sequence_runs _ _ ?_).1
    simp [Assignment.execute,Assignment.eval,t,ld.power,Store.put,Function.update,cur]
  have load : Loaded data t := (ld.update _ _).update _ _
  have zero' : t.reg (tmp N 0)=.scalar 0 := by simp [t,Store.put,Function.update,zero]
  by_cases hc : c=0
  · have test : (Comparison.equal (tmp N 1) (tmp N 0)).target s=some true := by simp [Comparison.target,cur,zero,hc]
    exact ⟨s,(yes test (Routine.skip_runs s)).mono (by decide) le_rfl,rfl,ld,zero,by simpa [hc] using prev⟩
  have test : (Comparison.equal (tmp N 1) (tmp N 0)).target s=some false := by simp [Comparison.target,cur,zero,hc]
  have best : Best t (some ((data i).1,c)) := by simp [Best,t,Store.put,Function.update,hc]
  cases b with
  | none =>
    have empty : (Comparison.equal (tmp N 3) (tmp N 0)).target s=some true := by
      change s.reg (tmp N 3)=.scalar 0 at prev
      simp [Comparison.target,prev,zero]
    exact ⟨t,(no test (yes empty ins)).mono (by decide) le_rfl,rfl,load,zero',by simpa [hc,consider] using best⟩
  | some u =>
    obtain ⟨ex,co,nz⟩ := prev
    have nonempty : (Comparison.equal (tmp N 3) (tmp N 0)).target s=some false := by simp [Comparison.target,co,zero,nz]
    by_cases h : (data i).1 ≤ u.1
    · have lower : (Comparison.less (tmp N 2) (expSlot i)).target s=some false := by simp [Comparison.target,ex,ld.power,h]
      exact ⟨t,no test (no nonempty (no lower ins)),rfl,load,zero',by simpa [hc,h,consider] using best⟩
    · have lower : (Comparison.less (tmp N 2) (expSlot i)).target s=some true := by simp [Comparison.target,ex,ld.power,lt_of_not_ge h]
      exact ⟨s,(no test (no nonempty (yes lower (Routine.skip_runs s)))).mono (by decide) le_rfl,rfl,ld,zero,by simpa [hc,h,consider,Best] using And.intro ex (And.intro co nz)⟩

def select (all : List (Fin N)) (F : ℕ) : List (Fin N) → Routine (width N) F
  | [] => (Assignment.constant 0 (tmp N 3)).routine F
  | i::xs => Routine.seq (tmp N 0) (select all F xs)
      (Routine.seq (tmp N 0) (coefficients i F all) (candidate i F))

theorem select_run (all xs : List (Fin N)) (data : Fin N→Term) (s : Store (width N) F) (ld : Loaded data s)
    (zero : s.reg (tmp N 0)=.scalar 0) :
    ∃ t, (select all F xs).Runs s t ((3*all.length+10)*xs.length+1) s.size ∧ t.heap=s.heap ∧ Loaded data t ∧
      t.reg (tmp N 0)=.scalar 0 ∧ Best t (leading (all.map data) (xs.map data)).ret := by
  induction xs with
  | nil =>
    exact ⟨_,Assignment.runs rfl,rfl,ld.update _ _,by simp [Store.put,Function.update,zero],by simp [leading,Best,Store.put]⟩
  | cons i xs ih =>
    obtain ⟨t,walk,he,ld',z,b⟩ := ih
    let c := (coefficient (data i).1 (all.map data)).ret
    let u := t.put (tmp N 1) (.scalar c)
    have z' : u.reg (tmp N 0)=.scalar 0 := by simp [u,Store.put,Function.update,z]
    obtain ⟨v,last,eq,load,zv,best⟩ := candidate_run i data u (ld'.update _ _) z' c (by simp [u,Store.put]) _ (b.put_one _)
    have uSize : u.size=s.size := by simp [u,Store.size,Store.put,he]
    have tSize : t.size=s.size := by simp [Store.size,he]
    have run := Routine.seq_runs (tmp N 0) walk (Routine.seq_runs (tmp N 0) (coefficients_run i all data t ld') last)
    refine ⟨v,?_,eq.trans he,load,zv,?_⟩
    · exact run.mono (by simp [Nat.mul_add]; omega) (by simp [uSize,tSize])
    · simpa [leading,Cslib.Algorithms.Lean.TimeM.ret_bind,c] using best

end DCH.Perturb.Sparse.Physical
