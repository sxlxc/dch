module

public import DCH.Lower.Continuation
public import DCH.Lower.HullReduction

/-! An algebraic RAM implementing insertion and extreme-point queries. The
two real argument registers and the two real result registers may overlap. -/

@[expose] public section

namespace DCH.Lower

open RealRAM

structure ExtremeProgram (C : Type) where
  code : Program C
  initial : C
  entry : Bool → C → C
  argX : ℕ
  argY : ℕ
  distinct : argX ≠ argY
  outX : ℕ
  outY : ℕ

structure ExtremeOp where
  query : Bool
  argument : Point

def ExtremeOp.hullOp (op : ExtremeOp) : HullOp :=
  if op.query then .extreme op.argument else .insert op.argument

namespace ExtremeProgram

def empty {C : Type} (P : ExtremeProgram C) : Config C := (P.initial, fun _ => 0)

def writeArgs {C σ : Type} (P : ExtremeProgram C) (l : ℕ → σ) (x y : σ) : ℕ → σ :=
  Function.update (Function.update l P.argX x) P.argY y

def start {C : Type} (P : ExtremeProgram C) (s : Config C) (op : ExtremeOp) : Config C :=
  (P.entry op.query s.1, P.writeArgs s.2 op.argument.1 op.argument.2)

def result {C : Type} (P : ExtremeProgram C) (s : Config C) : Point := (s.2 P.outX,s.2 P.outY)

theorem read_args {C σ : Type} (P : ExtremeProgram C) (l : ℕ → σ) (x y : σ) (u : σ → ℝ) :
    u ∘ P.writeArgs l x y = P.writeArgs (u ∘ l) (u x) (u y) := by
  funext a
  by_cases hy : a = P.argY
  · subst a; simp [writeArgs]
  · by_cases hx : a = P.argX
    · subst a; simp [writeArgs,Function.update_of_ne hy]
    · simp [writeArgs,Function.update_of_ne hy,Function.update_of_ne hx]

end ExtremeProgram

/-- Specification for the insertion-only lower bound. A return bit distinguishes
an extreme point from the empty answer on a query. -/
structure ExtremeSpec {C : Type} (P : ExtremeProgram C) (rep : Config C → Finset Point → Prop) : Prop where
  empty : rep P.empty ∅
  total : ∀ s S (op : ExtremeOp), rep s S → op.hullOp.legal S →
    ∃ b v c, Call P.code (P.start s op) b v c
  correct : ∀ s S (op : ExtremeOp), rep s S → op.hullOp.legal S →
    ∀ b v c, Call P.code (P.start s op) b v c → rep v (op.hullOp.apply S) ∧
      ValidAnswer S op.hullOp (if op.query then (if b then .extreme (P.result v) else .empty) else .done)

inductive ExtremeBatch {C : Type} (P : ExtremeProgram C) :
    Config C → List ExtremeOp → List (Bool × Point) → Config C → ℕ → Prop where
  | nil (s) : ExtremeBatch P s [] [] s 0
  | cons {s t u op ops b ans c d} (first : Call P.code (P.start s op) b t c)
      (rest : ExtremeBatch P t ops ans u d) :
      ExtremeBatch P s (op::ops) ((b,P.result t)::ans) u (c+d)

def insertOp (p : Point) : ExtremeOp := ⟨false,p⟩

def extremeOp (d : Point) : ExtremeOp := ⟨true,d⟩

theorem ExtremeBatch.append {C : Type} {P : ExtremeProgram C} {s t u ops next ans more c d}
    (one : ExtremeBatch P s ops ans t c) (two : ExtremeBatch P t next more u d) :
    ExtremeBatch P s (ops++next) (ans++more) u (c+d) := by
  induction one with
  | nil => simpa using two
  | cons first _ ih => simpa [Nat.add_assoc] using ExtremeBatch.cons first (ih two)

/-- The upper budget is evaluated at the number of distinct insertions in this
fresh batch, as follows for a nondecreasing uniform amortized time bound. -/
def ExtremeBatchBudget {C : Type} (P : ExtremeProgram C) (I q : ℕ → ℝ) : Prop :=
  ∃ F : ℝ, 1 ≤ F ∧ ∀ (xs ds : List Point), xs.Nodup → (∀ v ∈ ds, v ≠ 0) →
    ∀ ans v c, ExtremeBatch P P.empty (xs.map insertOp ++ ds.map extremeOp) ans v c →
      c ≤ F*(xs.length*I xs.length + ds.length*q xs.length)

/-- Execute a fresh insertion sequence starting at a represented existing set. -/
theorem ExtremeSpec.run_inserts {C : Type} {P : ExtremeProgram C} {rep}
    (hs : ExtremeSpec P rep) (xs : List Point) {s S} (hr : rep s S) (hn : xs.Nodup)
    (hf : ∀ a ∈ xs, a ∉ S) :
    ∃ pre t c, ExtremeBatch P s (xs.map insertOp) pre t c ∧ pre.length = xs.length ∧
      rep t (S ∪ xs.toFinset) := by
  induction xs generalizing s S with
  | nil => exact ⟨[],s,0,.nil _,rfl,by simpa using hr⟩
  | cons a as ih =>
    have hl : (insertOp a).hullOp.legal S := hf a (by simp)
    obtain ⟨b,t,c,hc⟩ := hs.total _ _ _ hr hl
    have hn' := List.nodup_cons.mp hn
    have hr' := (hs.correct _ _ _ hr hl _ _ _ hc).1
    obtain ⟨pre,u,d,hb,he,hu⟩ := ih hr' hn'.2 (by
      intro x hx
      change x ∉ Insert.insert a S
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun h => hn'.1 (h ▸ hx),hf x (by simp [hx])⟩)
    exact ⟨_::pre,u,c+d,.cons hc hb,by simp [he],by
      simpa [insertOp,ExtremeOp.hullOp,HullOp.apply,Finset.union_insert] using hu⟩

/-- On a nonempty set the actual answer of each valid query has a returned point. -/
theorem ExtremeSpec.run_queries {C : Type} {P : ExtremeProgram C} {rep}
    (hs : ExtremeSpec P rep) (ds : List Point) {s S} (hr : rep s S) (hn : S.Nonempty)
    (hf : ∀ a ∈ ds, a ≠ 0) :
    ∃ answers t c, ExtremeBatch P s (ds.map extremeOp) (answers.map (fun p => (true,p))) t c ∧
      List.Forall₂ (fun d p => ValidAnswer S (.extreme d) (.extreme p)) ds answers := by
  induction ds generalizing s with
  | nil => exact ⟨[],s,0,.nil _,.nil⟩
  | cons a as ih =>
    have hl : (extremeOp a).hullOp.legal S := trivial
    obtain ⟨b,t,c,hc⟩ := hs.total _ _ _ hr hl
    obtain ⟨hr',ha⟩ := hs.correct _ _ _ hr hl _ _ _ hc
    have hb : b = true := by
      cases b
      · exact False.elim (hn.ne_empty ha)
      · rfl
    subst b
    obtain ⟨as',u,d,hm,hw⟩ := ih hr' (fun x hx => hf x (by simp [hx]))
    exact ⟨P.result t::as',u,c+d,.cons hc hm,.cons ha hw⟩

end DCH.Lower
