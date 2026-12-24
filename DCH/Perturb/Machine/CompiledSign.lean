module

public import DCH.Perturb.Machine.ScalarBank
import Mathlib.Tactic

/-! Compile unexpanded scalar operands and the complete sign decision to
one program. Neither the instruction text nor its clock bound depends on
the operand values, historical tag sizes, or the current heap. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical
open PointerMachine Filter
open ScalarBank
open scoped Classical

structure Table (N V : ℕ) where
  power : Fin N → PointerMachine.Expr (Fin V)
  coeff : Fin N → PointerMachine.Expr (Fin V)

namespace Table

def cap (q : Table N V) : ℕ :=
  Finset.univ.sup fun i => max (q.power i).cells (q.coeff i).cells

theorem power_le (q : Table N V) (i : Fin N) : (q.power i).cells ≤ q.cap :=
  (le_max_left ..).trans (Finset.le_sup (f:=fun j => max (q.power j).cells (q.coeff j).cells) (Finset.mem_univ i))
theorem coeff_le (q : Table N V) (i : Fin N) : (q.coeff i).cells ≤ q.cap :=
  (le_max_right ..).trans (Finset.le_sup (f:=fun j => max (q.power j).cells (q.coeff j).cells) (Finset.mem_univ i))

def populate (q : Table N V) (F : ℕ) : List (Fin N) → Routine (registers N V q.cap) F
  | [] => Routine.skip _ _
  | i::xs => Routine.seq (slot V q.cap (tmp N 0)) (q.populate F xs)
      (Routine.seq (slot V q.cap (tmp N 0)) (write (q.power i) (expSlot i) q.cap F) (write (q.coeff i) (coeffSlot i) q.cap F))

private theorem e_ne_c (i j : Fin N) : expSlot i≠coeffSlot j := by
  intro h; have eq := congrArg Fin.val h; simp [expSlot,coeffSlot] at eq; omega

theorem populate_run (q : Table N V) (xs : List (Fin N)) (val : Fin V → ℝ)
    (s : Store (registers N V q.cap) F) (ty : Typed val s) :
    ∃ t, (q.populate F xs).Runs s t ((4*q.cap+6)*xs.length) s.size ∧ t.heap=s.heap ∧ Typed val t ∧
      ∀ i ∈ xs, t.reg (slot V q.cap (expSlot i))=.scalar ((q.power i).eval val) ∧
        t.reg (slot V q.cap (coeffSlot i))=.scalar ((q.coeff i).eval val) := by
  induction xs with
  | nil => exact ⟨s,by simpa [populate] using Routine.skip_runs s,rfl,ty,by simp⟩
  | cons i xs ih =>
    obtain ⟨a,walk,ha,ta,prior⟩ := ih
    obtain ⟨b,ex,hb,tb,vb,kb⟩ := write_run (q.power i) (expSlot i) (q.power_le i) val a ta
    obtain ⟨t,co,ht,tt,vt,kt⟩ := write_run (q.coeff i) (coeffSlot i) (q.coeff_le i) val b tb
    have asize : a.size=s.size := by simp [Store.size,ha]
    have bsize : b.size=s.size := by simp [Store.size,hb,ha]
    have run := Routine.seq_runs (slot V q.cap (tmp N 0)) walk (Routine.seq_runs (slot V q.cap (tmp N 0)) ex co)
    refine ⟨t,run.mono (by have := q.power_le i; have := q.coeff_le i; simp [Nat.mul_add]; omega)
        (by simp [asize,bsize]),ht.trans (hb.trans ha),tt,?_⟩
    intro j hj
    rw [List.mem_cons] at hj
    by_cases eq : j=i
    · subst j
      exact ⟨(kt _ (e_ne_c i i)).trans vb,vt⟩
    · obtain ⟨v,w⟩ := prior j (hj.resolve_left eq)
      have ee : expSlot j≠expSlot i := fun h => eq (Fin.ext (by have e := congrArg Fin.val h; simpa [expSlot] using e))
      have cc : coeffSlot j≠coeffSlot i := fun h => eq (Fin.ext (by have e := congrArg Fin.val h; simpa [coeffSlot] using e))
      exact ⟨(kt _ (e_ne_c j i)).trans ((kb _ ee).trans v),(kt _ cc).trans ((kb _ (Ne.symm (e_ne_c i j))).trans w)⟩

def routine (q : Table N V) (F : ℕ) : Routine (registers N V q.cap) F :=
  Routine.seq (slot V q.cap (tmp N 0)) (q.populate F (List.finRange N))
    ((signCode (List.finRange N) F).bank (extra V q.cap))

def clock (q : Table N V) := (4*q.cap+6)*N+budget N+1

theorem compare (q : Table N V) (val : Fin V → ℝ) (k : Fin N → ℕ)
    (powers : ∀ i, (q.power i).eval val = (k i : ℝ)) (s : Store (registers N V q.cap) F) (ty : Typed val s) :
    let terms := (List.finRange N).map (fun i => (k i,(q.coeff i).eval val))
    ∃ t o, (q.routine F).Runs s t q.clock s.size ∧ t.heap=s.heap ∧ Typed val t ∧
      t.reg (slot V q.cap (tmp N 1))=.scalar (encode o) ∧ ∀ᶠ η in PositiveLimit, HasSign o ((polynomial terms).eval η) := by
  obtain ⟨a,setup,ha,ta,values⟩ := q.populate_run (List.finRange N) val s ty
  let data (i : Fin N) : Term := (k i,(q.coeff i).eval val)
  have loaded : Loaded data a.base := ⟨fun i => (values i (List.mem_finRange i)).1.trans (by simp [data,powers]),
    fun i => (values i (List.mem_finRange i)).2⟩
  obtain ⟨b,o,run,he,out,spec⟩ := sign_eventually (List.finRange N) data a.base loaded
  have rb := Routine.bank_runs _ a.extra run
  rw [Store.extend_base] at rb
  have aSize : a.base.size=s.size := by simp [Store.base,Store.size,ha]
  have whole := Routine.seq_runs (slot V q.cap (tmp N 0)) setup rb
  refine ⟨b.extend a.extra,o,?_,he.trans ha,?_,?_,spec⟩
  · simpa only [routine,clock,List.length_finRange,aSize,max_self,Nat.add_right_comm _ 1 _] using whole
  · intro x
    simpa [Store.extend,Store.extra,input] using ta x
  · simpa [Store.extend,slot] using out

end Table
end DCH.Perturb.Sparse.Physical
