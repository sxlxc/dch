module

public import DCH.Lower.Expressions

/-! Charged algebraic reductions to scalar and line oracles. Each ordinary
RAM subroutine may read its two argument registers, return a bit and two
coordinates, and keep its entire final state for the following call. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

open RealRAM AlgebraicTree

inductive OracleTest (α : Type) where
  | always (b : Bool)
  | test (p : ScalarExpr α) (op : Test) (expected : Bool)

def OracleTest.accept {α : Type} (v : α → ℝ) : OracleTest α → Bool
  | .always b => b
  | .test p op b => op.eval (p.value v) == b

def OracleTest.cost {α : Type} : OracleTest α → ℕ
  | .always _ => 1
  | .test p _ _ => p.cost + 2

def OracleTest.compile {α σ : Type} (idx : α → σ) (next : AlgebraicTree σ) :
    OracleTest α → AlgebraicTree σ
  | .always b => if b then next else .leaf false
  | .test p op b =>
    p.compile idx fun f i => .branch op i
      (if b then next.rename f else .leaf false) (if b then .leaf false else next.rename f)

theorem OracleTest.correct {α σ : Type} (t : OracleTest α) (idx : α → σ)
    (next : AlgebraicTree σ) (z : σ → ℝ) {b c} (h : next.run z = some (b,c)) :
    ∃ d ≤ c+t.cost, (t.compile idx next).run z = some (t.accept (z ∘ idx) && b,d) := by
  cases t with
  | always r =>
    cases r
    · exact ⟨1,by simp [cost],rfl⟩
    · exact ⟨c,by simp [cost],h⟩
  | test p op r =>
    obtain ⟨d,hd,hr⟩ := p.correct idx (fun f i => .branch op i (if r then next.rename f else .leaf false)
      (if r then .leaf false else next.rename f)) z (B := c+2) (b := (op.eval (p.value (z ∘ idx)) == r) && b) (by
      intro τ f i u hf hi
      cases r <;> cases he : op.eval (p.value (z ∘ idx))
      · exact ⟨c+1,by omega,by simp [AlgebraicTree.run,hi,he,run_rename,hf,h]⟩
      · exact ⟨2,by omega,by simp [AlgebraicTree.run,hi,he]⟩
      · exact ⟨2,by omega,by simp [AlgebraicTree.run,hi,he]⟩
      · exact ⟨c+1,by omega,by simp [AlgebraicTree.run,hi,he,run_rename,hf,h]⟩)
    exact ⟨d,by simp [cost]; omega,hr⟩

/-- The two result variables are left and right coordinates, selected by a Boolean. -/
def resultVars {α β : Type} (x : α → β) (px py : β) : α ⊕ Bool → β :=
  Sum.elim x (fun b => if b then py else px)

theorem resultVars_comp {α β γ : Type} (f : β → γ) (x : α → β) (px py : β) :
    f ∘ resultVars x px py = resultVars (f ∘ x) (f px) (f py) := by
  funext i; rcases i with a|b
  · rfl
  · cases b <;> rfl

structure OracleCall (α : Type) where
  query : Bool
  argX : ScalarExpr α
  argY : ScalarExpr α
  check : Bool → OracleTest (α ⊕ Bool)

def OracleCall.operation {α : Type} (x : α → ℝ) (k : OracleCall α) : ExtremeOp :=
  ⟨k.query,k.argX.value x,k.argY.value x⟩

def OracleCall.accepts {α : Type} (x : α → ℝ) : List (OracleCall α) → List (Bool × Point) → Bool
  | [], [] => true
  | k::ks, (present,p)::ps => (k.check present).accept (resultVars x p.1 p.2) && accepts x ks ps
  | _, _ => false

def OracleCall.cost {α : Type} (k : OracleCall α) :=
  k.argX.cost + k.argY.cost + max (k.check true).cost (k.check false).cost

def oracleTree {C α σ : Type} (P : ExtremeProgram C) (fuel : ℕ) (input : α → σ)
    (state : C) (layout : ℕ → σ) : List (OracleCall α) → AlgebraicTree σ
  | [] => .leaf true
  | k::ks => k.argX.compile input fun f a => k.argY.compile (f ∘ input) fun g b =>
    withCall P.code fuel (P.entry k.query state) (P.writeArgs (g ∘ f ∘ layout) (g a) b)
      (fun j s present l => (k.check present).compile
        (resultVars (j ∘ g ∘ f ∘ input) (l P.outX) (l P.outY))
        (oracleTree P fuel (j ∘ g ∘ f ∘ input) s l ks))

theorem oracleTree_correct {C α σ : Type} (P : ExtremeProgram C) (fuel : ℕ) (input : α → σ)
    (state : C) (layout : ℕ → σ) (ks : List (OracleCall α)) (z : σ → ℝ) {ans v cost}
    (h : ExtremeBatch P (state,z ∘ layout) (ks.map (OracleCall.operation (z ∘ input))) ans v cost)
    (hc : cost ≤ fuel) : ∃ c ≤ cost+(ks.map OracleCall.cost).sum+1,
    (oracleTree P fuel input state layout ks).run z = some (OracleCall.accepts (z ∘ input) ks ans,c) := by
  induction ks generalizing σ state ans cost with
  | nil => cases h; exact ⟨1,by simp,rfl⟩
  | cons k ks ih =>
    cases h with
    | @cons _ t _ _ _ present ans c d first rest =>
      let r := (k.check present).accept (resultVars (z ∘ input) (P.result t).1 (P.result t).2) &&
        OracleCall.accepts (z ∘ input) ks ans
      let B := d + (ks.map OracleCall.cost).sum + 1
      let T := (k.check present).cost
      have post {τ : Type} (j : σ → τ) (l : ℕ → τ) (u : τ → ℝ) (hj : u ∘ j = z)
          (hl : u ∘ l = t.2) : ∃ e ≤ B+T,
          ((k.check present).compile (resultVars (j ∘ input) (l P.outX) (l P.outY))
            (oracleTree P fuel (j ∘ input) t.1 l ks)).run u = some (r,e) := by
        have hx : u ∘ (j ∘ input) = z ∘ input := by rw [←Function.comp_assoc,hj]
        obtain ⟨a,ha,hr⟩ := ih (j ∘ input) t.1 l u (by simpa [hx,hl] using rest) (by omega)
        obtain ⟨e,he,hv⟩ := (k.check present).correct (resultVars (j ∘ input) (l P.outX) (l P.outY)) _ _ hr
        have hpx : u (l P.outX) = t.2 P.outX := congrFun hl _
        have hpy : u (l P.outY) = t.2 P.outY := congrFun hl _
        exact ⟨e,by dsimp [B,T]; omega,by
          simpa [r,resultVars_comp,hx,ExtremeProgram.result,hpx,hpy] using hv⟩
      obtain ⟨et,het,hrt⟩ := k.argX.correct input _ z (B := c+(B+T)+k.argY.cost) (b := r) (by
        intro τ f a u hu ha
        apply k.argY.correct (f ∘ input) _ u (B := c+(B+T))
        intro δ g b y hy hb
        have hfg : y ∘ g ∘ f = z := by rw [←Function.comp_assoc,hy,hu]
        have hval : y (g a) = k.argX.value (z ∘ input) := (congrFun hy a).trans ha
        have hargs : y ∘ P.writeArgs (g ∘ f ∘ layout) (g a) b =
            P.writeArgs (z ∘ layout) (k.argX.value (z ∘ input)) (k.argY.value (z ∘ input)) := by
          rw [P.read_args,←Function.comp_assoc,hy,←Function.comp_assoc,hu,hval,hb,
            ←Function.comp_assoc,hu]
        change Call P.code (P.entry k.query state,P.writeArgs (z ∘ layout) _ _) present t c at first
        apply withCall_correct P.code fuel _ _ (fun j s bit l => (k.check bit).compile
          (resultVars (j ∘ g ∘ f ∘ input) (l P.outX) (l P.outY))
          (oracleTree P fuel (j ∘ g ∘ f ∘ input) s l ks)) _ (c := c) (b := present) (endState := t)
          (hargs.symm ▸ first) (by omega)
        intro ρ j l w hj hl
        apply post (j ∘ g ∘ f) l w _ hl
        rw [←Function.comp_assoc,hj,hfg])
      have ht : T ≤ max (k.check true).cost (k.check false).cost := by cases present <;> simp [T]
      exact ⟨et,by simp only [List.map_cons,List.sum_cons,OracleCall.cost]; dsimp [B] at het; omega,hrt⟩

def startOracleTree {C α : Type} (P : ExtremeProgram C) (seed : α) (fuel : ℕ) (ks : List (OracleCall α)) :
    AlgebraicTree α :=
  .compute (.binary .mul (.const 0) seed) (oracleTree P fuel some P.initial (fun _ => none) ks)

theorem startOracleTree_correct {C α : Type} (P : ExtremeProgram C) (seed : α) (fuel : ℕ)
    (ks : List (OracleCall α)) (x : α → ℝ) {ans v cost}
    (h : ExtremeBatch P P.empty (ks.map (OracleCall.operation x)) ans v cost) (hc : cost ≤ fuel) :
    ∃ c ≤ fuel+(ks.map OracleCall.cost).sum+2,
      (startOracleTree P seed fuel ks).run x = some (OracleCall.accepts x ks ans,c) := by
  obtain ⟨c,hl,hr⟩ := oracleTree_correct P fuel some P.initial (fun _ => none) ks (extend x 0) h hc
  refine ⟨c+1,by omega,?_⟩
  simp only [startOracleTree,AlgebraicTree.run,Instruction.eval,Operand.read,zero_mul]
  change ((oracleTree P fuel some P.initial (fun _ => none) ks).run (extend x 0)).bind _ = _
  rw [hr]
  rfl

end DCH.Lower
