module

public import DCH.Lower.Batch
public import DCH.Lower.PathVariety

/-! Compile a sequence of persistent membership calls into one algebraic
computation tree. Input coordinates remain available through pinned indices.
A single fuel budget is shared by all calls. -/

@[expose] public section

namespace DCH.Lower

open RealRAM AlgebraicTree

/-- A planned call holds the index of its raw input key. -/
structure QueryKey (ι : Type) where
  query : Bool
  index : ι

def QueryKey.realize {ι : Type} (x : ι → ℝ) (k : QueryKey ι) : MembershipOp :=
  if k.query then .member (x k.index) else .insert (x k.index)

def QueryKey.entry {C ι : Type} (k : QueryKey ι) (P : MembershipProgram C) (state : C) : C :=
  if k.query then P.memberEntry state else P.insertEntry state

@[simp] theorem QueryKey.realize_key {ι : Type} (x : ι → ℝ) (k : QueryKey ι) :
    (k.realize x).key = x k.index := by cases k with | mk b i => cases b <;> rfl

@[simp] theorem QueryKey.realize_query {ι : Type} (x : ι → ℝ) (k : QueryKey ι) :
    (k.realize x).isQuery = k.query := by cases k with | mk b i => cases b <;> rfl

/-- A first call is already inside its subroutine at pc=state. Later calls
start with the just-returned machine registers. An accepting leaf means that
every membership answer was false. -/
def compileBatch {C ι : Type} (P : MembershipProgram C) {σ : Type} :
    ℕ → C → (ι → σ) → (ℕ → σ) → Bool → List (QueryKey ι) → AlgebraicTree σ
  | 0, _, _, _, _, _ => .leaf false
  | fuel+1, state, input, layout, query, keys =>
    match P.code state with
    | .halt b =>
      if query && b then .leaf false else
      match keys with
      | [] => .leaf true
      | k::ks => compileBatch P fuel (k.entry P state) input
          (Function.update layout P.argument (input k.index)) k.query ks
    | .advance next => compileBatch P fuel next input layout query keys
    | .copy i j next =>
      compileBatch P fuel next input (Function.update layout j (layout i)) query keys
    | .compute op j next =>
      .compute (op.rename layout) (compileBatch P fuel next (some ∘ input)
        (updateLayout layout j) query keys)
    | .branch test i yes no =>
      .branch test (layout i) (compileBatch P fuel yes input layout query keys)
        (compileBatch P fuel no input layout query keys)

/-- Check that every query in an actual call/answer sequence returned false. -/
def acceptsAnswers {ι : Type} : List (QueryKey ι) → List Bool → Bool
  | [], [] => true
  | k::ks, b::bs => !(k.query && b) && acceptsAnswers ks bs
  | _, _ => false

private theorem read_update {σ : Type} (z : σ → ℝ) (layout : ℕ → σ) (j : ℕ) (a : σ) :
    z ∘ Function.update layout j a = Function.update (z ∘ layout) j (z a) := by
  funext i
  by_cases h : i = j
  · subst i; simp
  · simp [Function.update_of_ne h]

private theorem read_new {σ : Type} (z : σ → ℝ) (layout : ℕ → σ) (j : ℕ) (r : ℝ) :
    extend z r ∘ updateLayout layout j = Function.update (z ∘ layout) j r := by
  funext i
  by_cases h : i = j
  · subst i; simp [updateLayout,extend]
  · simp [updateLayout,extend,Function.update_of_ne h]

/-- Actual costs may be unevenly distributed over the calls. The same compiled
tree accepts exactly the trace answer, charging at most the pooled budget. -/
theorem compileBatch_correct {C ι σ : Type} (P : MembershipProgram C) (fuel : ℕ)
    (state : C) (input : ι → σ) (layout : ℕ → σ) (query : Bool) (keys : List (QueryKey ι))
    (z : σ → ℝ) {s u : Config C} {c d : ℕ} {b : Bool} {bs : List Bool}
    (call : Call P.code (state,z ∘ layout) b s c)
    (more : MembershipBatch P s (keys.map (QueryKey.realize (z ∘ input))) bs u d)
    (budget : c+d ≤ fuel) :
    ∃ t ≤ fuel, (compileBatch P fuel state input layout query keys).run z =
      some (!(query && b) && acceptsAnswers keys bs,t) := by
  induction fuel generalizing σ state keys s c d bs query b with
  | zero => have := call.cost_pos; omega
  | succ fuel ih =>
    cases call with
    | halt h =>
      by_cases hit : (query && b) = true
      · exact ⟨1, by omega, by simp [compileBatch,h,hit,AlgebraicTree.run]⟩
      · have hn : (query && b) = false := Bool.eq_false_iff.mpr hit
        cases keys with
        | nil =>
          cases more
          exact ⟨1,by omega,by simp [compileBatch,h,hn,AlgebraicTree.run,acceptsAnswers]⟩
        | cons k ks =>
          cases more with
          | cons cc rest =>
            have cs := cc
            change Call _ (if (k.realize _).isQuery then _ else _,_) _ _ _ at cs
            rw [QueryKey.realize_query,QueryKey.realize_key] at cs
            change Call _ (k.entry P state, Function.update (z ∘ layout) P.argument (z (input k.index))) _ _ _ at cs
            rw [← read_update] at cs
            obtain ⟨t,ht,hr⟩ := ih _ input _ _ ks z cs rest (by omega)
            refine ⟨t,by omega,?_⟩
            simpa [compileBatch,h,hn,acceptsAnswers,QueryKey.entry] using hr
    | @next _ mid _ _ cost hm cc =>
      cases hs : P.code state with
      | halt r => simp [step,hs] at hm
      | advance next =>
        simp [step,hs] at hm; subst mid
        obtain ⟨t,ht,hr⟩ := ih next input layout query keys z cc more (by omega)
        exact ⟨t,by omega,by simpa [compileBatch,hs] using hr⟩
      | copy i j next =>
        simp [step,hs] at hm; subst mid
        rw [← read_update z layout j (layout i)] at cc
        obtain ⟨t,ht,hr⟩ := ih next input _ query keys z cc more (by omega)
        exact ⟨t,by omega,by simpa [compileBatch,hs] using hr⟩
      | compute op j next =>
        cases hv : op.eval (z ∘ layout) with
        | none => simp [step,hs,hv] at hm
        | some r =>
          simp [step,hs,hv] at hm; subst mid
          rw [← read_new] at cc
          obtain ⟨t,ht,hr⟩ := ih next (some ∘ input) _ query keys (extend z r) cc more (by omega)
          exact ⟨t+1,by omega,by simp [compileBatch,hs,AlgebraicTree.run,hv,hr]⟩
      | branch test i yes no =>
        simp [step,hs] at hm; subst mid
        cases ht : test.eval (z (layout i)) with
        | false =>
          simp [ht] at cc
          obtain ⟨t,hc,hr⟩ := ih no input layout query keys z cc more (by omega)
          exact ⟨t+1,by omega,by simp [compileBatch,hs,AlgebraicTree.run,ht,hr]⟩
        | true =>
          simp [ht] at cc
          obtain ⟨t,hc,hr⟩ := ih yes input layout query keys z cc more (by omega)
          exact ⟨t+1,by omega,by simp [compileBatch,hs,AlgebraicTree.run,ht,hr]⟩

end DCH.Lower
