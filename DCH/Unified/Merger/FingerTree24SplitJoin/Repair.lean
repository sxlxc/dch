module

public import DCH.Unified.Merger.FingerTree24SplitJoin.EndItem
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- Registers surviving deletion carry the separator and the other tree's handles. -/
def saves (i : Fin R) : Step R 10 → Bool
  | .clear d | .const _ d | .copy _ d | .read _ _ d | .alloc d => i != d
  | .seq p q | .ifEq _ _ p q | .ifLt _ _ p q => saves i p && saves i q
  | _ => true

theorem saves_reg {q : Step R 10} {s t : Store24} {i : Fin R}
    (ok : saves i q = true) (ex : q.exec s = some t) : t.reg i = s.reg i := by
  induction q generalizing s t with
  | seq p q ih jh =>
    obtain ⟨u, ep, eq⟩ := Option.bind_eq_some_iff.mp ex
    exact (jh (Bool.and_eq_true_iff.mp ok).2 eq).trans (ih (Bool.and_eq_true_iff.mp ok).1 ep)
  | ifEq x y p q ih jh =>
    rw [Step.exec] at ex
    split at ex
    · exact ih (Bool.and_eq_true_iff.mp ok).1 ex
    · exact jh (Bool.and_eq_true_iff.mp ok).2 ex
  | ifLt x y p q ih jh =>
    cases hx : s.reg x <;> simp [Step.exec, hx] at ex
    cases hy : s.reg y <;> simp [hy] at ex
    split at ex
    · exact ih (Bool.and_eq_true_iff.mp ok).1 ex
    · exact jh (Bool.and_eq_true_iff.mp ok).2 ex
  | read b f d | write b f d =>
    cases hb : s.reg b <;> simp [Step.exec, hb] at ex
    rename_i x
    cases hl : s.heap.lookup x <;> simp [hl] at ex
    subst t
    first | rfl | exact Function.update_of_ne (by simpa [saves] using ok) _ _
  | free p =>
    cases hp : s.reg p <;> simp [Step.exec, hp] at ex
    rw [← ex.2]
  | skip => exact congrArg (fun u => u.reg i) (Option.some.inj ex).symm
  | _ =>
    simp only [Step.exec, Option.some.injEq] at ex
    subst t
    exact Function.update_of_ne (by simpa [saves] using ok) _ _

structure Saved (s t : Store24) : Prop where
  item : t.reg rItem = s.reg rItem
  key : t.reg rKey = s.reg rKey
  pay : t.reg rPay = s.reg rPay
  prev : t.reg reg21 = s.reg reg21

theorem Saved.trans {s t u : Store24} (h : Saved s t) (k : Saved t u) : Saved s u :=
  ⟨k.item.trans h.item, k.key.trans h.key, k.pay.trans h.pay, k.prev.trans h.prev⟩

theorem saved_step {q : Step R 10} {s t : Store24}
    (ok : saves rItem q ∧ saves rKey q ∧ saves rPay q ∧ saves reg21 q)
    (ex : q.exec s = some t) : Saved s t :=
  ⟨saves_reg ok.1 ex, saves_reg ok.2.1 ex, saves_reg ok.2.2.1 ex, saves_reg ok.2.2.2 ex⟩

/-- The repair bound strengthened with register preservation for the join caller. -/
theorem repair_saved_runs {H : ℕ} {items : List Item} {frame : Rows} :
    ∀ (n : ℕ) {h : ℕ} {ctx : NPath h H} {uAddr : ℕ} {u : UnderFocus h} {owned : Rows} {s : Store24},
      underCredit ctx u = n →
      UnderInv ctx uAddr u items owned s frame →
      ∃ (t : Store24) (owned' : Rows) (root' phi' work : ℕ),
        repairLoopRoutine.Runs s t work s.size ∧
        Saved s t ∧ t.size ≤ s.size ∧
        t.heap = owned' ∪ frame ∧
        owned'.Disjoint frame ∧
        t.reg rRoot = .ptr root' ∧
        t.reg rNull = .nil ∧
        Tree24Model root' items phi' owned' ∧
        work + K_del * phi' ≤ K_del * n + 3 * K_del := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro h ctx uAddr u owned s hn hinv
      have hne4 : s.reg reg4 ≠ s.reg rNull := by rw [hinv.hregUnder, hinv.hregNull]; simp
      obtain ⟨t, hstep, hpost⟩ := repairStep_exec hinv
      have keep := saved_step (q := repairStep) (by decide) hstep
      obtain ⟨hrunStep, hszStep⟩ := repairStep.sound rGuard hstep
      rw [repairStep_allocs, Nat.add_zero] at hrunStep hszStep
      rcases hpost with ⟨root', phi', owned', hh', hd', hrR', hrN', hr4', hmod', hcr'⟩ |
        ⟨h', ctx', uAddr', u', owned', hinv', hdrop⟩
      · have hdone := whileNeq_done (x := reg4) (y := rNull) (g := rGuard)
          (body := repairStep.toRoutine rGuard) (s := t) (hr4'.trans hrN'.symm)
        have hfull := whileNeq_step hne4 hrunStep hdone
        refine ⟨t, owned', root', phi', repairStep.cost + 2 + 1,
          hfull.mono le_rfl (by simp only [max_le_iff]; omega), keep, hszStep, hh', hd', hrR', hrN', hmod', ?_⟩
        rw [hn] at hcr'
        have hK : K_del = repairStep.cost + 3 := rfl
        have h1 : K_del * phi' ≤ K_del * (n + 2) := Nat.mul_le_mul_left K_del hcr'
        have h2 : K_del * (n + 2) = K_del * n + 2 * K_del := by ring
        omega
      · have hlt : underCredit ctx' u' < n := by omega
        obtain ⟨fin, ownedF, rootF, phiF, workRest, hrunRest, keep', hszRest, hhF, hdF, hrRF, hrNF, hmodF, hworkRest⟩ :=
          ih (underCredit ctx' u') hlt rfl hinv'
        have hfull := whileNeq_step hne4 hrunStep hrunRest
        refine ⟨fin, ownedF, rootF, phiF, repairStep.cost + 2 + workRest,
          hfull.mono le_rfl (by simp only [max_le_iff]; omega), keep.trans keep', hszRest.trans hszStep, hhF, hdF, hrRF, hrNF, hmodF, ?_⟩
        have hK : K_del = repairStep.cost + 3 := rfl
        have : K_del * n = K_del * underCredit ctx' u' + 2 * K_del := by rw [← hn, ← hdrop]; ring
        omega
