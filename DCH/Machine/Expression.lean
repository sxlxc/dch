module

public import DCH.Machine.Assignments
import Mathlib.Tactic

/-! Compile a finite real expression into straight-line scalar instructions.
Temporary registers are indexed by the nodes of its syntax tree. The proof
tracks every written register and allows disjoint callers to keep live values. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine

inductive Expr (V : Type) where
  | var (x : V)
  | const (value : ℝ)
  | binary (op : Arithmetic) (l r : Expr V)

namespace Expr

def eval (v : V → ℝ) : Expr V → ℝ
  | .var x => v x
  | .const a => a
  | .binary op l r => op.eval (l.eval v) (r.eval v)

def cells : Expr V → ℕ
  | .var _ | .const _ => 1
  | .binary _ l r => 1+l.cells+r.cells

theorem cells_pos (e : Expr V) : 0<e.cells := by cases e <;> simp [cells]

def ops (read : V → Fin R) (tmp : ℕ → Fin R) (start : ℕ) : Expr V → List (Assignment R)
  | .var x => [.copy (read x) (tmp start)]
  | .const a => [.constant a (tmp start)]
  | .binary op l r =>
    l.ops read tmp (start+1) ++ r.ops read tmp (start+1+l.cells) ++
      [.arithmetic op (tmp (start+1)) (tmp (start+1+l.cells)) (tmp start)]

theorem ops_length (read : V → Fin R) (tmp : ℕ → Fin R) (start : ℕ) (e : Expr V) :
    (e.ops read tmp start).length=e.cells := by
  induction e generalizing start with
  | var | const => rfl
  | binary op l r il ir => simp [ops,cells,il,ir]; omega

private theorem exec_append {s u t : Store R F} {as bs : List (Assignment R)}
    (first : Assignment.execute s as=some u) (last : Assignment.execute u bs=some t) :
    Assignment.execute s (as++bs)=some t := by
  induction as generalizing s with
  | nil => obtain rfl := Option.some.inj first; exact last
  | cons a as ih =>
    cases h : a.eval s with
    | none => simp [Assignment.execute,h] at first
    | some v => exact (by simpa [Assignment.execute,h] using ih (by simpa [Assignment.execute,h] using first : Assignment.execute v as=some u))

/-- The resulting scalar is at the first temporary. Registers not in the
assigned interval have exactly their incoming words, including pointers. -/
theorem execute (e : Expr V) (read : V → Fin R) (tmp : ℕ → Fin R) (start : ℕ)
    (values : V → ℝ) (m : Store R F) (typed : ∀ x, m.reg (read x)=.scalar (values x))
    (apart : ∀ x i, start ≤ i → i < start+e.cells → read x ≠ tmp i)
    (inj : ∀ i j, start ≤ i → i < start+e.cells → start ≤ j → j < start+e.cells → tmp i=tmp j → i=j) :
    ∃ n, Assignment.execute m (e.ops read tmp start)=some n ∧ n.reg (tmp start)=.scalar (e.eval values) ∧
      ∀ v, (∀ i, start ≤ i → i < start+e.cells → v ≠ tmp i) → n.reg v=m.reg v := by
  induction e generalizing start m with
  | var x =>
    refine ⟨_,rfl,by simpa [Store.put,eval] using typed x,?_⟩
    exact fun v outside => Function.update_of_ne (outside start le_rfl (by simp [cells])) ..
  | const a =>
    refine ⟨_,rfl,by simp [Store.put,eval],?_⟩
    exact fun v outside => Function.update_of_ne (outside start le_rfl (by simp [cells])) ..
  | binary op l r il ir =>
    simp only [cells] at apart inj ⊢
    have hl := l.cells_pos
    have hr := r.cells_pos
    obtain ⟨a,first,lval,keptL⟩ := il (start+1) m typed
      (fun x i lo hi => apart x i (by omega) (by omega))
      (fun i j li hi lj hj same => inj i j (by omega) (by omega) (by omega) (by omega) same)
    have typed' (x) : a.reg (read x)=.scalar (values x) :=
      (keptL _ (fun i lo hi => apart x i (by omega) (by omega))).trans (typed x)
    obtain ⟨b,second,rval,keptR⟩ := ir (start+1+l.cells) a typed'
      (fun x i lo hi => apart x i (by omega) (by omega))
      (fun i j li hi lj hj same => inj i j (by omega) (by omega) (by omega) (by omega) same)
    have retained : b.reg (tmp (start+1))=.scalar (l.eval values) :=
      (keptR _ (fun i lo hi same => by
        have := inj (start+1) i (by omega) (by omega) (by omega) (by omega) same
        omega)).trans lval
    let t := b.put (tmp start) (.scalar (op.eval (l.eval values) (r.eval values)))
    have done_ : Assignment.execute b [.arithmetic op (tmp (start+1)) (tmp (start+1+l.cells)) (tmp start)]=some t := by
      simp [Assignment.execute,Assignment.eval,retained,rval,t]
    exact ⟨t,exec_append (exec_append first second) done_,by simp [t,Store.put,eval],
      fun v outside => (Function.update_of_ne (outside start le_rfl (by omega)) ..).trans
        ((keptR v (fun i lo hi => outside i (by omega) (by omega))).trans (keptL v (fun i lo hi => outside i (by omega) (by omega))))⟩

end Expr
end DCH.PointerMachine
