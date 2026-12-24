module

public import DCH.Perturb.FixedUnivariate
public import DCH.Perturb.FixedWeight
import Mathlib.Tactic

/-! Arithmetic expressions over ordinary scalar registers and the formal parameters. Composition and relabelling are performed once when producing the fixed program. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

open MvPolynomial
variable {α β X Y V : Type} {a : X → α → ℝ} {b : Y → β → ℝ} {l : Filter X}
  {f g : (V → ℝ) → X → ℝ}

def Form (a : X → α → ℝ) (f : (V → ℝ) → X → ℝ) :=
  ∃p : MvPolynomial (V ⊕ α) ℝ,∀v x,eval (Sum.elim v (a x)) p=f v x

namespace Form

theorem scalar (r : ℝ) : Form a (fun (_ : V → ℝ) _ => r) :=
  ⟨C r,fun _ _ => eval_C _⟩

theorem input (i : V) : Form a (fun v _ => v i) :=
  ⟨MvPolynomial.X (.inl i),fun _ _ => by rw [eval_X];rfl⟩

theorem slot (i : α) : Form a (fun (_ : V → ℝ) x => a x i) :=
  ⟨MvPolynomial.X (.inr i),fun _ _ => by rw [eval_X];rfl⟩

theorem add (h : Form a f) (k : Form a g) : Form a (fun v x => f v x+g v x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun v x => by rw [map_add,hp,hq]⟩

theorem mul (h : Form a f) (k : Form a g) : Form a (fun v x => f v x*g v x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun v x => by rw [map_mul,hp,hq]⟩

theorem sub (h : Form a f) (k : Form a g) : Form a (fun v x => f v x-g v x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p-q,fun v x => by rw [map_sub,hp,hq]⟩

theorem neg (h : Form a f) : Form a (fun v x => -f v x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨-p,fun v x => by rw [map_neg,hp]⟩

theorem pow (h : Form a f) (n : ℕ) : Form a (fun v x => f v x^n) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p^n,fun v x => by rw [map_pow,hp]⟩

theorem subst {U : Type} {t : (V → ℝ) → X → U → ℝ}
    (inputs : ∀i,Form a (fun v x => t v x i)) (p : MvPolynomial U ℝ) :
    Form a (fun v x => eval (t v x) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval_C] using (scalar (a:=a) (V:=V) r)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (inputs i)

theorem compare (h : Form a f) (ready : Compiles l a) :
    ∃xs : Tape V,∀v : V → ℝ,∀ᶠ x in l,HasSign (test v xs) (f v x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨xs,ok⟩ := ready p
  exact ⟨xs,fun v => by simpa only [hp] using ok v⟩

end Form

def Follows (a : X → α → ℝ) (b : Y → β → ℝ) (h : X → Y) :=
  ∀i : β,∃j : α,∀x,a x j=b (h x) i

abbrev both (a : X → α → ℝ) (b : Y → β → ℝ) :=
  fun z : X × Y => Sum.elim (a z.1) (b z.2)

theorem left : Follows (both a b) a Prod.fst := fun i => ⟨.inl i,fun _ => rfl⟩
theorem right : Follows (both a b) b Prod.snd := fun i => ⟨.inr i,fun _ => rfl⟩

theorem Follows.refl (a : X → α → ℝ) : Follows a a id := fun i => ⟨i,fun _ => rfl⟩

theorem Follows.trans {γ Z : Type} {c : Z → γ → ℝ} {p : X → Y} {q : Y → Z}
    (u : Follows a b p) (w : Follows b c q) : Follows a c (fun x => q (p x)) := by
  intro i
  obtain ⟨j,h⟩ := w i
  obtain ⟨k,r⟩ := u j
  exact ⟨k,fun x => (r x).trans (h _)⟩

theorem Follows.load {p : X → Y} (u : Follows a b p) (i : β) :
    Form a (fun (_ : V → ℝ) x => b (p x) i) := by
  obtain ⟨j,e⟩ := u i
  simpa only [e] using (Form.slot (a:=a) (V:=V) j)

end DCH.Perturb.Fixed
