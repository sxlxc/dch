module

public import DCH.Lower.Tree

/-! Unrolling an algebraic real-RAM at a fixed input size. Discrete control
determines addresses. It can store integer registers and pointers. The only
control edge depending on a real value is a binary test. -/

@[expose] public section

namespace DCH.AlgebraicTree

def Operand.rename {ι κ : Type} (f : ι → κ) : Operand ι → Operand κ
  | .reg i => .reg (f i)
  | .const c => .const c

def Instruction.rename {ι κ : Type} (f : ι → κ) : Instruction ι → Instruction κ
  | .binary op a b => .binary op (a.rename f) (f b)
  | .sqrt a => .sqrt (f a)

@[simp] theorem Operand.read_rename {ι κ : Type} (f : ι → κ) (x : κ → ℝ) (a : Operand ι) :
    (a.rename f).read x = a.read (x ∘ f) := by cases a <;> rfl

@[simp] theorem Instruction.eval_rename {ι κ : Type} (f : ι → κ) (x : κ → ℝ)
    (op : Instruction ι) : (op.rename f).eval x = op.eval (x ∘ f) := by
  cases op with
  | sqrt => rfl
  | binary op a b => cases op <;> simp [Instruction.rename, Instruction.eval]

def rename {ι κ : Type} : AlgebraicTree ι → (ι → κ) → AlgebraicTree κ
  | .leaf b, _ => .leaf b
  | .compute op t, f => .compute (op.rename f) (t.rename (Option.map f))
  | .branch test i l r, f => .branch test (f i) (l.rename f) (r.rename f)

theorem run_rename {ι κ : Type} (t : AlgebraicTree ι) (f : ι → κ) (z : κ → ℝ) :
    (t.rename f).run z = t.run (z ∘ f) := by
  induction t generalizing κ with
  | leaf => rfl
  | compute op t ih =>
    cases hv : op.eval (z ∘ f) with
    | none => simp [rename,run,hv]
    | some r =>
      have he : extend z r ∘ Option.map f = extend (z ∘ f) r := by
        funext i; cases i <;> rfl
      simp [rename,run,hv,ih,he]
  | branch test i l r il ir => simp [rename,run,il,ir]

end DCH.AlgebraicTree

namespace DCH.RealRAM

open AlgebraicTree

/-- A discrete control state determines the next command, its register
addresses, and the possible successor control states. -/
inductive Command (C : Type) where
  | halt (answer : Bool)
  | advance (next : C)
  | copy (source destination : ℕ) (next : C)
  | compute (op : Instruction ℕ) (destination : ℕ) (next : C)
  | branch (test : Test) (source : ℕ) (yes no : C)

abbrev Program (C : Type) := C → Command C

/-- A bounded run, charging one step per instruction (including termination).
Fuel exhaustion and invalid arithmetic both return no result. -/
noncomputable def run {C : Type} (p : Program C) :
    ℕ → C → (ℕ → ℝ) → Option Bool
  | 0, _, _ => none
  | fuel+1, state, x =>
    match p state with
    | .halt b => some b
    | .advance next => run p fuel next x
    | .copy i j next => run p fuel next (Function.update x j (x i))
    | .compute op j next => do
      let v ← op.eval x
      run p fuel next (Function.update x j v)
    | .branch test i yes no =>
      run p fuel (if test.eval (x i) then yes else no) x

def updateLayout {ι : Type} (layout : ℕ → ι) (j : ℕ) : ℕ → Option ι :=
  Function.update (some ∘ layout) j none

private theorem extend_layout {ι : Type} (x : ι → ℝ) (layout : ℕ → ι) (j : ℕ) (v : ℝ) :
    extend x v ∘ updateLayout layout j = Function.update (x ∘ layout) j v := by
  funext i
  by_cases h : i = j
  · subst i; simp [updateLayout, extend]
  · simp [updateLayout, extend, Function.update_of_ne h]

private theorem copy_layout {ι : Type} (x : ι → ℝ) (layout : ℕ → ι) (i j : ℕ) :
    x ∘ Function.update layout j (layout i) = Function.update (x ∘ layout) j (x (layout i)) := by
  funext a
  by_cases h : a = j
  · subst a; simp
  · simp [Function.update_of_ne h]

/-- Symbolically track which previously computed value a real register holds.
A pure discrete step or a copy requires no arithmetic vertex. -/
def unroll {C : Type} (p : Program C) {ι : Type} :
    ℕ → C → (ℕ → ι) → AlgebraicTree ι
  | 0, _, _ => .leaf false
  | fuel+1, state, layout =>
    match p state with
    | .halt b => .leaf b
    | .advance next => unroll p fuel next layout
    | .copy i j next => unroll p fuel next (Function.update layout j (layout i))
    | .compute op j next =>
      .compute (op.rename layout) (unroll p fuel next (updateLayout layout j))
    | .branch test i yes no =>
      .branch test (layout i) (unroll p fuel yes layout) (unroll p fuel no layout)

/-- A terminating RAM run compiles to a valid path with at most the same cost.
The same tree and initial register layout work for every real input. -/
theorem unroll_correct {C ι : Type} (p : Program C) (fuel : ℕ) (state : C)
    (layout : ℕ → ι) (x : ι → ℝ) {b : Bool} (h : run p fuel state (x ∘ layout) = some b) :
    ∃ c ≤ fuel, (unroll p fuel state layout).run x = some (b,c) := by
  induction fuel generalizing ι state with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases hs : p state with
    | halt r =>
      simp [run, hs] at h
      exact ⟨1, by omega, by simp [unroll, hs, AlgebraicTree.run, h]⟩
    | advance next =>
      simp only [run, hs] at h
      obtain ⟨c,hc,hr⟩ := ih next layout x h
      exact ⟨c, by omega, by simpa [unroll, hs] using hr⟩
    | copy i j next =>
      simp only [run, hs] at h
      change run p fuel next (Function.update (x ∘ layout) j (x (layout i))) = some b at h
      rw [← copy_layout x layout i j] at h
      obtain ⟨c,hc,hr⟩ := ih next _ x h
      exact ⟨c, by omega, by simpa [unroll, hs] using hr⟩
    | compute op j next =>
      cases ho : op.eval (x ∘ layout) with
      | none => simp [run, hs, ho] at h
      | some v =>
        simp only [run, hs, ho, ← extend_layout] at h
        obtain ⟨c,hc,hr⟩ := ih next _ (extend x v) h
        exact ⟨c+1, by omega, by simp [unroll, hs, AlgebraicTree.run, ho, hr]⟩
    | branch test i yes no =>
      cases ht : test.eval (x (layout i)) with
      | true =>
        simp [run, hs, ht, Function.comp_apply] at h
        obtain ⟨c,hc,hr⟩ := ih yes layout x h
        exact ⟨c+1, by omega, by simp [unroll, hs, AlgebraicTree.run, ht, hr]⟩
      | false =>
        simp [run, hs, ht, Function.comp_apply] at h
        obtain ⟨c,hc,hr⟩ := ih no layout x h
        exact ⟨c+1, by omega, by simp [unroll, hs, AlgebraicTree.run, ht, hr]⟩

theorem decidesWithin_unroll {C ι : Type} (p : Program C) (fuel : ℕ) (state : C)
    (layout : ℕ → ι) (W : Set (ι → ℝ))
    (h : ∀ x, ∃ b, run p fuel state (x ∘ layout) = some b ∧ (b = true ↔ x ∈ W)) :
    (unroll p fuel state layout).DecidesWithin W fuel := by
  intro x
  obtain ⟨b,hr,hb⟩ := h x
  obtain ⟨c,hc,ht⟩ := unroll_correct p fuel state layout x hr
  exact ⟨b,c,ht,hc,hb⟩

end DCH.RealRAM
