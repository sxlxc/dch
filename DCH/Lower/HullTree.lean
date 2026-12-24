module

public import DCH.Lower.HullProgram
public import DCH.Lower.DisjointTree

/-! Unroll successive planar insert and extreme calls with fixed linear
overhead for geometric comparisons on the two returned coordinates. -/

@[expose] public section

namespace DCH.Lower

open AlgebraicTree RealRAM

/-- The data register supplies x; the tag is optional and unique in the
fresh reduction. A query compares a supplied absolute threshold to the
gap, or tests an untagged point for exact contact with the parabola. -/
inductive TestMode where
  | gap (threshold : ℝ)
  | contact

/-- The data list is presented as a sequence of geometric operations with
parameters referring to raw input coordinates or fixed tags. -/
inductive HullKey (ι : Type) where
  | insert (key : ι) (tag : ℕ)
  | query (key : ι) (test : TestMode)

def HullKey.operation {ι : Type} (x : ι → ℝ) : HullKey ι → ExtremeOp
  | .insert i tag => insertOp (x i,-(x i)^2-tag)
  | .query i _ => extremeOp (2*x i,1)

/-- The Boolean means that this query contributes to accepting disjointness.
Both the fresh gap test and the unrestricted membership test use (2b,1). -/
noncomputable def TestMode.accept (m : TestMode) (b : ℝ) (p : Point) : Bool :=
  match m with
  | .gap t => decide (t < b^2-dot (2*b,1) p)
  | .contact => decide (dot (2*b,1) p ≠ b^2)

noncomputable def HullKey.acceptAnswers {ι : Type} (x : ι → ℝ) : List (HullKey ι) → List (Bool × Point) → Bool
  | [], [] => true
  | .insert _ _ :: ks, _::as => acceptAnswers x ks as
  | .query i m :: ks, (b,p)::as => b && m.accept (x i) p && acceptAnswers x ks as
  | _, _ => false

/-- Evaluate a fixed arithmetic instruction and continue with its new value. -/
def bindArithmetic {σ : Type} (op : Instruction σ)
    (next : (σ → Option σ) → Option σ → AlgebraicTree (Option σ)) : AlgebraicTree σ :=
  .compute op (next some none)

theorem run_bindArithmetic {σ : Type} (z : σ → ℝ) (op : Instruction σ) {r : ℝ} (hr : op.eval z = some r)
    (next : (σ → Option σ) → Option σ → AlgebraicTree (Option σ))
    {b : Bool} {c : ℕ} (hc : (next some none).run (extend z r) = some (b,c)) :
    (bindArithmetic op next).run z = some (b,c+1) := by simp [bindArithmetic,AlgebraicTree.run,hr,hc]

/-- Two arithmetic vertices compute y=-x²-tag without assumption on x. -/
def makeTagged {σ : Type} (x : σ) (tag : ℕ)
    (K : ∀ {τ : Type}, (σ → τ) → τ → τ → AlgebraicTree τ) : AlgebraicTree σ :=
  bindArithmetic (.binary .mul (.reg x) x) fun f sq =>
  bindArithmetic (.binary .sub (.const (-(tag:ℝ))) sq) fun g y =>
  K (g ∘ f) (g (f x)) y

theorem makeTagged_run {σ : Type} (z : σ → ℝ) (x : σ) (tag : ℕ)
    (K : ∀ {τ : Type}, (σ → τ) → τ → τ → AlgebraicTree τ) {b B}
    (h : ∀ {τ : Type} (f : σ → τ) (i j : τ) (u : τ → ℝ), u ∘ f = z →
      u i = z x → u j = -(z x)^2-tag → ∃ t ≤ B, (K f i j).run u = some (b,t)) :
    ∃ c ≤ B+2, (makeTagged x tag K).run z = some (b,c) := by
  let z' := extend z (z x*z x)
  let u := extend z' (-(tag:ℝ)-z x*z x)
  have hy : u none = -(z x)^2-tag := by dsimp [u,extend]; ring
  obtain ⟨c,hc,hr⟩ := h (some ∘ some) _ none u rfl (show u (some (some x)) = z x from rfl) hy
  exact ⟨c+2,by omega, run_bindArithmetic _ _ rfl _ (run_bindArithmetic _ _ rfl _ hr)⟩

/-- Prepare a direction in three arithmetic vertices. -/
def makeDirection {σ : Type} (x : σ)
    (K : ∀ {τ : Type}, (σ → τ) → τ → τ → AlgebraicTree τ) : AlgebraicTree σ :=
  bindArithmetic (.binary .mul (.const 2) x) fun f d =>
  bindArithmetic (.binary .mul (.const 0) d) fun g zero =>
  bindArithmetic (.binary .add (.const 1) zero) fun j one =>
  K (j ∘ g ∘ f) (j (g d)) one

theorem makeDirection_run {σ : Type} (z : σ → ℝ) (x : σ)
    (K : ∀ {τ : Type}, (σ → τ) → τ → τ → AlgebraicTree τ) {b B}
    (h : ∀ {τ : Type} (f : σ → τ) (i j : τ) (u : τ → ℝ), u ∘ f = z →
      u i = 2*z x → u j = 1 → ∃ t ≤ B, (K f i j).run u = some (b,t)) :
    ∃ c ≤ B+3, (makeDirection x K).run z = some (b,c) := by
  let d := 2*z x
  let z' := extend z d
  let z'' := extend z' (0*d)
  let u := extend z'' (1+0*d)
  obtain ⟨c,hc,hr⟩ := h (some ∘ some ∘ some) _ none u rfl
    (show u (some (some none)) = 2*z x from rfl) (by simp [u,extend])
  exact ⟨c+3,by omega, run_bindArithmetic _ _ rfl _
    (run_bindArithmetic _ _ rfl _ (run_bindArithmetic _ _ rfl _ hr))⟩

/-- Extract the gap using the original key, returned point, and fixed threshold.
The successful branch can then start the next machine call. -/
def testResult {σ : Type} (key px py : σ) (mode : TestMode) (K : AlgebraicTree σ) : AlgebraicTree σ :=
  bindArithmetic (.binary .mul (.reg key) key) fun f square =>
  bindArithmetic (.binary .mul (.const 2) (f key)) fun g twice =>
  bindArithmetic (.binary .mul (.reg twice) (g (f px))) fun j product =>
  bindArithmetic (.binary .add (.reg product) (j (g (f py)))) fun l score =>
  bindArithmetic (.binary .sub (.reg (l (j (g square)))) score) fun m gap =>
  let next := K.rename (m ∘ l ∘ j ∘ g ∘ f)
  match mode with
  | .contact => .branch .zero gap (.leaf false) next
  | .gap t => bindArithmetic (.binary .sub (.const t) gap) fun a diff =>
      .branch .nonnegative diff (.leaf false) (next.rename a)

theorem testResult_run {σ : Type} (x : σ → ℝ) (key px py : σ) (mode : TestMode) (K : AlgebraicTree σ)
    {b : Bool} {c : ℕ} (hr : K.run x = some (b,c)) :
    ∃ k ≤ c+8, (testResult key px py mode K).run x =
      some (mode.accept (x key) (x px,x py) && b,k) := by
  have hcomp {τ : Type} (u : τ → ℝ) (r : ℝ) : extend u r ∘ some = u := rfl
  have hcomp' {τ α : Type} (u : τ → ℝ) (r : ℝ) (f : α → τ) : extend u r ∘ some ∘ f = u ∘ f := rfl
  cases mode with
  | contact =>
    by_cases h : dot (2*x key,1) (x px,x py) = (x key)^2
    · refine ⟨7,by omega,?_⟩
      simp [dot,pow_two] at h
      simp [testResult,bindArithmetic,AlgebraicTree.run,Instruction.eval,Operand.read,extend,
        Test.eval,TestMode.accept,dot,run_rename,pow_two,h]
    · refine ⟨c+6,by omega,?_⟩
      simp [dot,pow_two] at h
      simp [testResult,bindArithmetic,AlgebraicTree.run,Instruction.eval,Operand.read,extend,
        Test.eval,TestMode.accept,dot,run_rename,pow_two,h,sub_ne_zero.mpr (Ne.symm h),hr,hcomp,hcomp']
  | gap t =>
    by_cases h : t < x key ^ 2 - dot (2*x key,1) (x px,x py)
    · refine ⟨c+7,by omega,?_⟩
      simp [dot,pow_two] at h
      simp [testResult,bindArithmetic,AlgebraicTree.run,Instruction.eval,Operand.read,extend,
        Test.eval,TestMode.accept,dot,run_rename,pow_two,h,show ¬ x key*x key ≤ t+(2*x key*x px + x py) by linarith,hr,hcomp,hcomp']
    · refine ⟨8,by omega,?_⟩
      simp [dot,pow_two] at h
      simp [testResult,bindArithmetic,AlgebraicTree.run,Instruction.eval,Operand.read,extend,
        Test.eval,TestMode.accept,dot,run_rename,pow_two,h]

/-- Compile the complete geometry batch. Each unrolled subroutine has the same
fuel cap, but its visited path is charged only for its own run. -/
def compileHull {C ι σ : Type} (P : ExtremeProgram C) (fuel : ℕ) (input : ι → σ)
    (state : C) (layout : ℕ → σ) : List (HullKey ι) → AlgebraicTree σ
  | [] => .leaf true
  | .insert i tag :: ks =>
    makeTagged (input i) tag fun f a b =>
      withCall P.code fuel (P.entry false state) (P.writeArgs (f ∘ layout) a b)
        (fun g s _ l => compileHull P fuel (g ∘ f ∘ input) s l ks)
  | .query i mode :: ks =>
    makeDirection (input i) fun f a b =>
      withCall P.code fuel (P.entry true state) (P.writeArgs (f ∘ layout) a b)
        (fun g s present l => if present then
          testResult (g (f (input i))) (l P.outX) (l P.outY) mode
            (compileHull P fuel (g ∘ f ∘ input) s l ks)
          else .leaf false)

theorem compileHull_correct {C ι σ : Type} (P : ExtremeProgram C) (fuel : ℕ) (input : ι → σ)
    (state : C) (layout : ℕ → σ) (ks : List (HullKey ι)) (z : σ → ℝ)
    {ans final cost} (hm : ExtremeBatch P (state,z ∘ layout) (ks.map (HullKey.operation (z ∘ input))) ans final cost)
    (hc : cost ≤ fuel) :
    ∃ c ≤ cost+11*ks.length+1, (compileHull P fuel input state layout ks).run z =
      some (HullKey.acceptAnswers (z ∘ input) ks ans,c) := by
  induction ks generalizing σ state ans cost with
  | nil =>
    cases hm
    exact ⟨1,by simp,rfl⟩
  | cons k ks ih =>
    cases hm with
    | @cons _ t _ _ _ r ans c d first rest =>
      have hcf : c ≤ fuel := by omega
      have hdf : d ≤ fuel := by omega
      cases k with
      | insert i tag =>
        let K {τ : Type} (f : σ → τ) (a b : τ) :=
          withCall P.code fuel (P.entry false state) (P.writeArgs (f ∘ layout) a b)
            (fun g s _ l => compileHull P fuel (g ∘ f ∘ input) s l ks)
        have localRun {τ : Type} (f : σ → τ) (a b : τ) (u : τ → ℝ) (hu : u ∘ f = z)
            (ha : u a = z (input i)) (hb : u b = -(z (input i))^2-tag) :
            ∃ v ≤ c+(d+11*ks.length+1), (K f a b).run u = some (HullKey.acceptAnswers (z ∘ input) ks ans,v) := by
          have hargs : u ∘ P.writeArgs (f ∘ layout) a b =
              P.writeArgs (z ∘ layout) (z (input i)) (-(z (input i))^2-tag) := by
            rw [P.read_args, ←Function.comp_assoc,hu,ha,hb]
          apply withCall_correct P.code fuel _ _ _ _ (c := c) (endState := t)
            (b := r) (hargs.symm ▸ first) hcf
          intro τ' g l z' hg hl
          have hxin : z' ∘ (g ∘ f ∘ input) = z ∘ input := by
            rw [← Function.comp_assoc,hg,← Function.comp_assoc,hu]
          exact ih (g ∘ f ∘ input) t.1 l z' (by simpa [hl,hxin] using rest) hdf
            |>.imp fun v hrun => ⟨hrun.1,by simpa [hxin] using hrun.2⟩
        obtain ⟨v,hv,hr⟩ := makeTagged_run z (input i) tag K localRun
        exact ⟨v,by simp; omega,hr⟩
      | query i mode =>
        let K {τ : Type} (f : σ → τ) (a b : τ) :=
          withCall P.code fuel (P.entry true state) (P.writeArgs (f ∘ layout) a b)
            (fun g s present l => if present then
              testResult (g (f (input i))) (l P.outX) (l P.outY) mode
                (compileHull P fuel (g ∘ f ∘ input) s l ks) else .leaf false)
        let result := r && mode.accept (z (input i)) (P.result t) && HullKey.acceptAnswers (z ∘ input) ks ans
        have localRun {τ : Type} (f : σ → τ) (a b : τ) (u : τ → ℝ) (hu : u ∘ f = z)
            (ha : u a = 2*z (input i)) (hb : u b = 1) :
            ∃ v ≤ c+(d+11*ks.length+1+8), (K f a b).run u = some (result,v) := by
          have hargs : u ∘ P.writeArgs (f ∘ layout) a b =
              P.writeArgs (z ∘ layout) (2*z (input i)) 1 := by
            rw [P.read_args, ←Function.comp_assoc,hu,ha,hb]
          apply withCall_correct P.code fuel _ _ _ _ (c := c) (endState := t)
            (b := r) (hargs.symm ▸ first) hcf
          intro τ' g l z' hg hl
          have hxin : z' ∘ (g ∘ f ∘ input) = z ∘ input := by
            rw [← Function.comp_assoc,hg,← Function.comp_assoc,hu]
          cases r
          · exact ⟨1,by omega,rfl⟩
          · obtain ⟨v,hv,hr⟩ := ih (g ∘ f ∘ input) t.1 l z' (by simpa [hl,hxin] using rest) hdf
            obtain ⟨w,hw,hr'⟩ := testResult_run z' (g (f (input i))) (l P.outX) (l P.outY) mode _ hr
            refine ⟨w,by omega,?_⟩
            have hx : z' (g (f (input i))) = z (input i) := congrFun hxin i
            have hpx : z' (l P.outX) = t.2 P.outX := congrFun hl P.outX
            have hpy : z' (l P.outY) = t.2 P.outY := congrFun hl P.outY
            simpa [result,ExtremeProgram.result,hx,hpx,hpy,hxin] using hr'
        obtain ⟨v,hv,hr⟩ := makeDirection_run z (input i) K localRun
        exact ⟨v,by simp; omega,hr⟩

end DCH.Lower
