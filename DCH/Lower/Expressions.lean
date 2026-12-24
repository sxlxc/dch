module

public import DCH.Lower.HullTree

/-! Arithmetic expressions used by the predecessor and kinetic-heap
reductions, compiled to charged real algebraic computation trees. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

open AlgebraicTree

inductive ScalarExpr (α : Type) where
  | var (i : α)
  | add (p q : ScalarExpr α)
  | sub (p q : ScalarExpr α)
  | mul (p q : ScalarExpr α)
  | scale (a : ℝ) (p : ScalarExpr α)
  | offset (a : ℝ) (p : ScalarExpr α)

namespace ScalarExpr

def value {α : Type} (x : α → ℝ) : ScalarExpr α → ℝ
  | .var i => x i
  | .add p q => p.value x + q.value x
  | .sub p q => p.value x - q.value x
  | .mul p q => p.value x * q.value x
  | .scale a p => a * p.value x
  | .offset a p => a + p.value x

def cost {α : Type} : ScalarExpr α → ℕ
  | .var _ => 0
  | .add p q | .sub p q | .mul p q => p.cost + q.cost + 1
  | .scale _ p | .offset _ p => p.cost+1

abbrev Return (σ : Type) := ∀ {τ : Type}, (σ → τ) → τ → AlgebraicTree τ

def binary {α σ : Type} (op : Arithmetic)
    (left right : ∀ {δ : Type}, (α → δ) → Return δ → AlgebraicTree δ)
    (x : α → σ) (K : Return σ) : AlgebraicTree σ :=
  left x fun f i => right (f ∘ x) fun g j =>
    bindArithmetic (.binary op (.reg (g i)) j) fun l v => K (l ∘ g ∘ f) v

def compile {α : Type} : (e : ScalarExpr α) → {σ : Type} → (α → σ) → Return σ → AlgebraicTree σ
  | .var i, _, x, K => K id (x i)
  | .add p q, _, x, K => binary .add p.compile q.compile x K
  | .sub p q, _, x, K => binary .sub p.compile q.compile x K
  | .mul p q, _, x, K => binary .mul p.compile q.compile x K
  | .scale a p, _, x, K => p.compile x fun f i =>
      bindArithmetic (.binary .mul (.const a) i) fun g v => K (g ∘ f) v
  | .offset a p, _, x, K => p.compile x fun f i =>
      bindArithmetic (.binary .add (.const a) i) fun g v => K (g ∘ f) v

def Correct {α : Type} (e : ScalarExpr α) : Prop :=
  ∀ {σ : Type} (x : α → σ) (K : Return σ) (z : σ → ℝ) {b B},
  (∀ {τ : Type} (f : σ → τ) (v : τ) (u : τ → ℝ), u ∘ f = z → u v = e.value (z ∘ x) →
    ∃ c ≤ B, (K f v).run u = some (b,c)) →
  ∃ c ≤ B + e.cost, (e.compile x K).run z = some (b,c)

private theorem binary_correct {α : Type} {p q : ScalarExpr α} (hp : p.Correct) (hq : q.Correct)
    (op : Arithmetic) (val : ℝ → ℝ → ℝ)
    (eval : ∀ {τ : Type} (y : τ → ℝ) i j,
      (Instruction.binary op (.reg i) j).eval y = some (val (y i) (y j)))
    {σ : Type} (x : α → σ) (K : Return σ) (z : σ → ℝ) {b B}
    (hk : ∀ {τ : Type} (f : σ → τ) (v : τ) (u : τ → ℝ), u ∘ f = z →
      u v = val (p.value (z ∘ x)) (q.value (z ∘ x)) → ∃ c ≤ B, (K f v).run u = some (b,c)) :
    ∃ c ≤ B+(p.cost+q.cost+1), (binary op p.compile q.compile x K).run z = some (b,c) := by
  have hh := hp x _ z (B := B+1+q.cost) (b := b) (by
    intro τ f i u hu hi
    apply hq (f ∘ x) _ u (B := B+1)
    intro δ g j y hy hj
    have hfg : y ∘ g ∘ f = z := by rw [←Function.comp_assoc,hy,hu]
    have hi' : y (g i) = p.value (z ∘ x) := (congrFun hy i).trans hi
    have hj' : y j = q.value (z ∘ x) := by rw [←Function.comp_assoc,hu] at hj; exact hj
    let v := val (y (g i)) (y j)
    obtain ⟨c,hc,hr⟩ := hk (some ∘ g ∘ f) none (extend y v) hfg (by
      change v = _; rw [←hi',←hj'])
    exact ⟨c+1,by omega,run_bindArithmetic y _ (eval y (g i) j) (fun l v => K (l ∘ g ∘ f) v) hr⟩)
  exact hh.imp fun c h => ⟨by omega,h.2⟩

theorem correct {α : Type} (e : ScalarExpr α) : e.Correct := by
  induction e with
  | var i =>
    intro σ x K z b B hk
    simpa [compile,cost] using hk id (x i) z rfl rfl
  | add p q hp hq =>
    intro σ x K z b B hk
    exact binary_correct hp hq .add (·+·) (fun _ _ _ => rfl) x K z hk
  | sub p q hp hq =>
    intro σ x K z b B hk
    exact binary_correct hp hq .sub (·-·) (fun _ _ _ => rfl) x K z hk
  | mul p q hp hq =>
    intro σ x K z b B hk
    exact binary_correct hp hq .mul (·*·) (fun _ _ _ => rfl) x K z hk
  | scale a p hp =>
    intro σ x K z b B hk
    obtain ⟨c,hc,hr⟩ := hp x _ z (b := b) (B := B+1) (by
      intro τ f i u hu hi
      obtain ⟨d,hd,hr⟩ := hk (some ∘ f) none (extend u (a*u i)) hu (by simp [value,extend,hi])
      exact ⟨d+1,by omega,run_bindArithmetic u (.binary .mul (.const a) i) rfl (fun g v => K (g ∘ f) v) hr⟩)
    exact ⟨c,by simp [cost]; omega,hr⟩
  | offset a p hp =>
    intro σ x K z b B hk
    obtain ⟨c,hc,hr⟩ := hp x _ z (b := b) (B := B+1) (by
      intro τ f i u hu hi
      obtain ⟨d,hd,hr⟩ := hk (some ∘ f) none (extend u (a+u i)) hu (by simp [value,extend,hi])
      exact ⟨d+1,by omega,run_bindArithmetic u (.binary .add (.const a) i) rfl (fun g v => K (g ∘ f) v) hr⟩)
    exact ⟨c,by simp [cost]; omega,hr⟩

end ScalarExpr
end DCH.Lower
