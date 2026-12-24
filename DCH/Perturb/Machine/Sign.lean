module

public import DCH.Perturb.Machine.Leading
import Mathlib.Tactic

/-! A heap-preserving finite routine for the exact sign at a positive
infinitesimal. The code takes exponent and coefficient operands in registers.
Its instruction bound depends only on the number of syntactic terms. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical
open PointerMachine Filter

def encode : Ordering → ℝ
  | .lt => -1
  | .eq => 0
  | .gt => 1

def outcome : Option Term → Ordering
  | none => .eq
  | some t => if t.2<0 then .lt else .gt

def finish (N F : ℕ) : Routine (width N) F :=
  Routine.branch (.equal (tmp N 3) (tmp N 0))
    ((Assignment.constant 0 (tmp N 1)).routine F)
    (Routine.branch (.less (tmp N 3) (tmp N 0))
      ((Assignment.constant (-1) (tmp N 1)).routine F) ((Assignment.constant 1 (tmp N 1)).routine F))

theorem finish_run (s : Store (width N) F) (zero : s.reg (tmp N 0)=.scalar 0) (b : Option Term) (h : Best s b) :
    (finish N F).Runs s (s.put (tmp N 1) (.scalar (encode (outcome b)))) 3 s.size := by
  cases b with
  | none =>
    have test : (Comparison.equal (tmp N 3) (tmp N 0)).target s=some true := by
      change s.reg (tmp N 3)=.scalar 0 at h
      simp [Comparison.target,zero,h]
    exact (yes test (Assignment.runs (a:=.constant 0 (tmp N 1)) rfl)).mono (by decide) le_rfl
  | some t =>
    obtain ⟨_,v,nz⟩ := h
    have neq : (Comparison.equal (tmp N 3) (tmp N 0)).target s=some false := by simp [Comparison.target,zero,v,nz]
    by_cases neg : t.2<0
    · have test : (Comparison.less (tmp N 3) (tmp N 0)).target s=some true := by simp [Comparison.target,zero,v,neg]
      simpa [outcome,neg,encode,finish] using no neq (yes test (Assignment.runs (a:=.constant (-1) (tmp N 1)) (s:=s) rfl))
    · have test : (Comparison.less (tmp N 3) (tmp N 0)).target s=some false := by simp [Comparison.target,zero,v,neg]
      simpa [outcome,neg,encode,finish] using no neq (no test (Assignment.runs (a:=.constant 1 (tmp N 1)) (s:=s) rfl))

def signCode (all : List (Fin N)) (F : ℕ) : Routine (width N) F :=
  Routine.seq (tmp N 0) ((Assignment.constant 0 (tmp N 0)).routine F)
    (Routine.seq (tmp N 0) (select all F all) (finish N F))

def budget (m : ℕ) := (3*m+10)*m+7

theorem sign_run (all : List (Fin N)) (data : Fin N → Term) (s : Store (width N) F) (ld : Loaded data s) :
    ∃ t, (signCode all F).Runs s t (budget all.length) s.size ∧ t.heap=s.heap ∧ Loaded data t ∧
      t.reg (tmp N 1)=.scalar (encode (sign (all.map data)).ret) := by
  let u := s.put (tmp N 0) (.scalar 0)
  obtain ⟨v,walk,he,hv,z,b⟩ := select_run all all data u (ld.update _ _) (by simp [u,Store.put])
  have done_ := finish_run v z _ b
  have run := Routine.seq_runs (tmp N 0) (Assignment.runs (a:=.constant 0 (tmp N 0)) (s:=s) rfl) (Routine.seq_runs (tmp N 0) walk done_)
  have vSize : v.size=s.size := by simp [Store.size,he,u,Store.put]
  refine ⟨_,run.mono (by unfold budget; omega) (max_le le_rfl (max_le le_rfl vSize.le)),he,hv.update _ _,?_⟩
  simp only [Store.put,Function.update_self,sign,Cslib.Algorithms.Lean.TimeM.ret_bind,Cslib.Algorithms.Lean.TimeM.ret_pure]
  cases (leading (all.map data) (all.map data)).ret <;> rfl

/-- A single instruction text works for every assignment of the input registers,
including repeated exponents and the identically zero polynomial. -/
theorem sign_eventually (all : List (Fin N)) (data : Fin N → Term) (s : Store (width N) F) (ld : Loaded data s) :
    ∃ t o, (signCode all F).Runs s t (budget all.length) s.size ∧ t.heap=s.heap ∧
      t.reg (tmp N 1)=.scalar (encode o) ∧ ∀ᶠ η in PositiveLimit, HasSign o ((polynomial (all.map data)).eval η) := by
  obtain ⟨t,run,h,_,out⟩ := sign_run all data s ld
  exact ⟨t,_,run,h,out,sign_correct _⟩

end DCH.Perturb.Sparse.Physical
