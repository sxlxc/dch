module

public import DCH.Lower.Calls

/-! A returning algebraic RAM call can be compiled with an arbitrary
continuation using its output registers. Only visited instructions contribute
to the cost of the resulting tree. -/

@[expose] public section

namespace DCH.RealRAM

open AlgebraicTree

/-- The continuation can access the input variables, all output registers, and
the returning discrete control state and bit. -/
abbrev Continuation (C σ : Type) := ∀ {τ : Type}, (σ → τ) → C → Bool → (ℕ → τ) → AlgebraicTree τ

def withCall {C σ : Type} (p : Program C) :
    ℕ → C → (ℕ → σ) → Continuation C σ → AlgebraicTree σ
  | 0, _, _, _ => .leaf false
  | fuel+1, state, layout, next =>
    match p state with
    | .halt b => next id state b layout
    | .advance state => withCall p fuel state layout next
    | .copy i j state => withCall p fuel state (Function.update layout j (layout i)) next
    | .compute op j state => .compute (op.rename layout)
      (withCall p fuel state (updateLayout layout j) (fun f s b l => next (f ∘ some) s b l))
    | .branch test i l r => .branch test (layout i)
      (withCall p fuel l layout next) (withCall p fuel r layout next)

theorem withCall_correct {C σ : Type} (p : Program C) (fuel : ℕ)
    (state : C) (layout : ℕ → σ) (next : Continuation C σ) (z : σ → ℝ)
    {b a : Bool} {endState : Config C} {c B : ℕ}
    (call : Call p (state,z ∘ layout) b endState c) (hf : c ≤ fuel)
    (post : ∀ {τ : Type} (f : σ → τ) (l : ℕ → τ) (u : τ → ℝ), u ∘ f = z →
      u ∘ l = endState.2 → ∃ k ≤ B, (next f endState.1 b l).run u = some (a,k)) :
    ∃ k ≤ c+B, (withCall p fuel state layout next).run z = some (a,k) := by
  induction fuel generalizing σ state c with
  | zero => have := call.cost_pos; omega
  | succ fuel ih =>
    cases call with
    | halt h =>
      obtain ⟨k,hk,hr⟩ := post id layout z rfl rfl
      exact ⟨k,by omega,by simpa [withCall,h] using hr⟩
    | @next _ mid _ _ cost hm cc =>
      cases hs : p state with
      | halt _ => simp [step,hs] at hm
      | advance n =>
        simp [step,hs] at hm; subst mid
        obtain ⟨k,hk,hr⟩ := ih n layout next z cc (by omega) post
        exact ⟨k,by omega,by simpa [withCall,hs] using hr⟩
      | copy i j n =>
        simp [step,hs] at hm; subst mid
        have he : z ∘ Function.update layout j (layout i) =
            Function.update (z ∘ layout) j (z (layout i)) := by
          funext i'
          by_cases hh : i' = j
          · subst i'; simp
          · simp [Function.update_of_ne hh]
        rw [←he] at cc
        obtain ⟨k,hk,hr⟩ := ih n _ next z cc (by omega) post
        exact ⟨k,by omega,by simpa [withCall,hs] using hr⟩
      | compute op j n =>
        cases hv : op.eval (z ∘ layout) with
        | none => simp [step,hs,hv] at hm
        | some r =>
          simp [step,hs,hv] at hm; subst mid
          have he : extend z r ∘ updateLayout layout j = Function.update (z ∘ layout) j r := by
            funext i
            by_cases hh : i = j
            · subst i; simp [updateLayout,extend]
            · simp [updateLayout,extend,Function.update_of_ne hh]
          rw [←he] at cc
          obtain ⟨k,hk,hr⟩ := ih n _ (fun f s b l => next (f ∘ some) s b l)
            (extend z r) cc (by omega) (fun f l u hu hl => post (f ∘ some) l u
              (by funext i; exact congrFun hu (some i)) hl)
          exact ⟨k+1,by omega,by simp [withCall,hs,AlgebraicTree.run,hv,hr]⟩
      | branch test i l r =>
        simp [step,hs] at hm; subst mid
        cases hx : test.eval (z (layout i)) with
        | false =>
          simp [hx] at cc
          obtain ⟨k,hk,hr⟩ := ih r layout next z cc (by omega) post
          exact ⟨k+1,by omega,by simp [withCall,hs,AlgebraicTree.run,hx,hr]⟩
        | true =>
          simp [hx] at cc
          obtain ⟨k,hk,hr⟩ := ih l layout next z cc (by omega) post
          exact ⟨k+1,by omega,by simp [withCall,hs,AlgebraicTree.run,hx,hr]⟩

end DCH.RealRAM
