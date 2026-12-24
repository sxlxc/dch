module

public import DCH.Perturb.Sign
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic

/-! A fixed list of scalar polynomials. Its answer is the first nonzero sign. Eliminating a further parameter only concatenates lists, so the length is independent of the real inputs. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

open MvPolynomial
variable {α β X Y : Type} {l : Filter X} {m : Filter Y} {a : X → α → ℝ} {b : Y → β → ℝ}

abbrev Tape (V : Type) := List (MvPolynomial V ℝ)

def test (v : α → ℝ) (xs : Tape α) := (compareCoeffs (xs.map (eval v))).1

theorem test_cons (v : α → ℝ) (p : MvPolynomial α ℝ) (xs : Tape α) :
    test v (p::xs)=if eval v p<0 then .lt else if 0<eval v p then .gt else test v xs := by
  simp only [test,List.map_cons,compareCoeffs]
  split
  · rfl
  split <;> rfl

theorem test_one (v : α → ℝ) (p : MvPolynomial α ℝ) :
    HasSign (test v [p]) (eval v p) := by
  rw [test_cons]
  split
  · assumption
  split
  · assumption
  · change eval v p=0
    exact le_antisymm (le_of_not_gt ‹¬0<eval v p›) (le_of_not_gt ‹¬eval v p<0›)

def prefer (o q : Ordering) := if o=.eq then q else o

theorem test_append (v : α → ℝ) (xs ys : Tape α) :
    test v (xs++ys)=prefer (test v xs) (test v ys) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,test_cons,test_cons,ih]
    split
    · rfl
    split <;> rfl

theorem prefer_head {o : Ordering} {x : ℝ} (h : HasSign o x)
    (v : α → ℝ) (p : MvPolynomial α ℝ) (xs : Tape α) (e : eval v p=x) :
    prefer o (test v xs)=test v (p::xs) := by
  rw [test_cons,e]
  cases o <;> simp only [HasSign] at h
  · simp [h,prefer]
  · simp [h,prefer]
  · simp [h,h.not_gt,prefer]

/-- Fixed parameter semantics. A tape contains real input variables only. -/
def Compiles (l : Filter X) (a : X → α → ℝ) :=
  ∀ {V : Type} (p : MvPolynomial (V ⊕ α) ℝ),∃ts : Tape V,
    ∀v : V → ℝ,∀ᶠ x in l,HasSign (test v ts) (eval (Sum.elim v (a x)) p)

theorem Compiles.list (h : Compiles l a) {V : Type} (xs : Tape (V ⊕ α)) :
    ∃ts : Tape V,∀v : V → ℝ,∀ᶠ x in l,test v ts=test (Sum.elim v (a x)) xs := by
  induction xs with
  | nil => exact ⟨[],fun _ => Eventually.of_forall fun _ => rfl⟩
  | cons p xs ih =>
    obtain ⟨first,sign⟩ := h p
    obtain ⟨tail,ok⟩ := ih
    refine ⟨first++tail,fun v => ?_⟩
    filter_upwards [sign v,ok v] with x h₁ h₂
    rw [test_append,h₂]
    exact prefer_head h₁ _ _ _ rfl

theorem Compiles.pair (ha : Compiles l a) (hb : Compiles m b) :
    Compiles (l.curry m) (fun (xy : X × Y) => Sum.elim (a xy.1) (b xy.2)) := by
  intro V p
  let f : V ⊕ (α ⊕ β) → (V ⊕ α) ⊕ β := (Equiv.sumAssoc V α β).symm
  obtain ⟨t,ht⟩ := hb (rename f p)
  obtain ⟨ts,ok⟩ := ha.list t
  refine ⟨ts,fun v => eventually_curry_iff.mpr ?_⟩
  filter_upwards [ok v] with x eq
  filter_upwards [ht (Sum.elim v (a x))] with y hy
  have e : Sum.elim (Sum.elim v (a x)) (b y) ∘ f = Sum.elim v (Sum.elim (a x) (b y)) := by
    funext i
    rcases i with i|i|i <;> rfl
  rw [eval_rename,e] at hy
  rw [eq]
  exact hy

end DCH.Perturb.Fixed
