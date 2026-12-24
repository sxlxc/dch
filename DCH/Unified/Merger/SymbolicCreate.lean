module

public import DCH.Unified.Merger.PerturbCmp
public import DCH.Unified.Merger.SymbolicClip
public import DCH.Merger.CreateShortcuts
import Mathlib.Tactic

/-! Symbolic abscissae used by the shortcut-creation scans.  This file keeps
the algebraic comparison layer separate from the physical row representation:
point/point and the denominator-cleared meet predicates are exactly the
compiled predicates from `PerturbCmp`. -/

@[expose] public section
noncomputable section

open Filter DCH DCH.PointerMachine DCH.Merger
open DCH.Perturb (HasSign)
open DCH.Unified.Merger.PerturbCmp
open scoped Classical

namespace DCH.Unified.Merger.SymbolicCreate

/-- An x-coordinate is either a tagged source point or the abscissa of the
intersection of two source lines. -/
inductive SymX where
  | point : TaggedPoint → SymX
  | meet : TaggedPoint → TaggedPoint → TaggedPoint → TaggedPoint → SymX
  deriving DecidableEq

/-- The real abscissa represented by a symbolic coordinate.  For a meet this
is the affine coordinate of its homogeneous representation. -/
def SymX.evalX (t : Params) : SymX → ℝ
  | .point p => (p.eval t).1
  | .meet a b c d => (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).1 /
      (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2

/-- The denominator condition needed to interpret every meet as an affine
coordinate. -/
def SymX.denominatorsNeZero (t : Params) : SymX → Prop
  | .point _ => True
  | .meet a b c d =>
      (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2 ≠ 0

def swapOrdering : Ordering → Ordering
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

private theorem hasSign_mul_pos {o : Ordering} {x y : ℝ}
    (h : HasSign o x) (hy : 0 < y) : HasSign o (x * y) := by
  cases o <;> simp only [HasSign] at h ⊢
  · exact mul_neg_of_neg_of_pos h hy
  · simp [h]
  · exact mul_pos h hy

private theorem hasSign_mul_pos_cancel {o : Ordering} {x y : ℝ}
    (h : HasSign o (x * y)) (hy : 0 < y) : HasSign o x := by
  cases o <;> simp only [HasSign] at h ⊢
  · by_contra hn
    have hx : 0 ≤ x := le_of_not_gt hn
    exact (not_lt_of_ge (mul_nonneg hx (le_of_lt hy))) h
  · rcases mul_eq_zero.mp h with hx | hy0
    · exact hx
    · exact False.elim ((ne_of_gt hy) hy0)
  · by_contra hn
    have hx : x ≤ 0 := le_of_not_gt hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hx (le_of_lt hy))) h

private theorem hasSign_swapOrdering_neg {o : Ordering} {x : ℝ}
    (h : HasSign o x) : HasSign (swapOrdering o) (-x) := by
  cases o <;> simp only [swapOrdering, HasSign] at h ⊢ <;> linarith

/-- The symbolic comparison dispatches to the three compiled polynomial
predicates.  Reversing the operands reverses the ordering. -/
def symCmpX : SymX → SymX → Ordering
  | .point a, .point b => decidePred polyCmpX ![a, b]
  | .meet a b c d, .point p => decidePred polyMeetXVsPt ![a, b, c, d, p]
  | .point p, .meet a b c d =>
      swapOrdering (decidePred polyMeetXVsPt ![a, b, c, d, p])
  | .meet a b c d, .meet e f g h =>
      decidePred polyMeetCmpX ![a, b, c, d, e, f, g, h]

@[simp] theorem swapOrdering_involutive (o : Ordering) :
    swapOrdering (swapOrdering o) = o := by cases o <;> rfl

/-- Point/point comparisons agree with the actual perturbed abscissae on the
eventual parameter set supplied by the compiled predicate suite. -/
theorem symCmpX_points_agree (U : Finset Point) :
    ∀ᶠ t in levels, ∀ a b : TaggedPoint,
      a ∈ activePool U → b ∈ activePool U →
      HasSign (symCmpX (.point a) (.point b))
        ((a.eval t).1 - (b.eval t).1) := by
  filter_upwards [suite_agrees U] with t hs
  rcases hs with ⟨_, _, hcmp, _, _, _, _⟩
  intro a b ha hb
  simpa [symCmpX, eval_polyCmpX] using hcmp a ha b hb

/-- The meet/point branch agrees with the denominator-cleared geometric
predicate.  The explicit equality records the positive square factor which
relates this polynomial to an affine-coordinate difference when the meet
denominator is nonzero. -/
theorem symCmpX_meet_point_agrees (U : Finset Point) :
    ∀ᶠ t in levels, ∀ a b c d p : TaggedPoint,
      a ∈ activePool U → b ∈ activePool U → c ∈ activePool U →
      d ∈ activePool U → p ∈ activePool U →
      HasSign (symCmpX (.meet a b c d) (.point p))
        (evalPoly polyMeetXVsPt (fun i => (![a, b, c, d, p] i).eval t)) := by
  filter_upwards [suite_agrees U] with t hs
  rcases hs with ⟨_, _, _, _, hmeet, _, _⟩
  intro a b c d p ha hb hc hd hp
  simpa only [symCmpX] using hmeet ![a, b, c, d, p]
    (by intro i; fin_cases i <;> assumption) |>.1

/-- The meet/meet branch agrees with its denominator-cleared polynomial
comparison; the multiplier is positive whenever both represented meets are
affine. -/
theorem symCmpX_meets_agree (U : Finset Point) :
    ∀ᶠ t in levels, ∀ a b c d e f g h : TaggedPoint,
      a ∈ activePool U → b ∈ activePool U → c ∈ activePool U →
      d ∈ activePool U → e ∈ activePool U → f ∈ activePool U →
      g ∈ activePool U → h ∈ activePool U →
      HasSign (symCmpX (.meet a b c d) (.meet e f g h))
        (evalPoly polyMeetCmpX (fun i => (![a, b, c, d, e, f, g, h] i).eval t)) := by
  filter_upwards [suite_agrees U] with t hs
  rcases hs with ⟨_, _, _, _, _, _, hmeet⟩
  intro a b c d e f g h ha hb hc hd he hf hg hh
  simpa only [symCmpX] using hmeet ![a, b, c, d, e, f, g, h]
    (by intro i; fin_cases i <;> assumption) |>.1

/-- Every branch of the symbolic comparator has the sign of the difference
between the represented affine abscissae, provided all inputs are in the
finite active pool and represented meets have nonzero homogeneous
denominators. -/
theorem symCmpX_agrees (U : Finset Point) :
    ∀ᶠ t in levels, ∀ x y : SymX,
      (∀ p ∈ (match x with
        | .point p => [p]
        | .meet a b c d => [a, b, c, d]), p ∈ activePool U) →
      (∀ p ∈ (match y with
        | .point p => [p]
        | .meet a b c d => [a, b, c, d]), p ∈ activePool U) →
      SymX.denominatorsNeZero t x → SymX.denominatorsNeZero t y →
      HasSign (symCmpX x y) (SymX.evalX t x - SymX.evalX t y) := by
  filter_upwards [suite_agrees U] with t hs
  rcases hs with ⟨_, _, hcmp, _, hmeet5, _, hmeet8⟩
  intro x y hx hy hdx hdy
  cases x with
  | point a =>
    cases y with
    | point b =>
      have ha : a ∈ activePool U := hx a (by simp)
      have hb : b ∈ activePool U := hy b (by simp)
      simpa [symCmpX, SymX.evalX] using hcmp a ha b hb
    | meet b c d e =>
      have ha : a ∈ activePool U := hx a (by simp)
      have hb : b ∈ activePool U := hy b (by simp)
      have hc : c ∈ activePool U := hy c (by simp)
      have hd : d ∈ activePool U := hy d (by simp)
      have he : e ∈ activePool U := hy e (by simp)
      have hpoly := hmeet5 ![b, c, d, e, a]
        (by intro i; fin_cases i <;> assumption)
      have hden : (homMeet (b.eval t) (c.eval t) (d.eval t) (e.eval t)).2.2 ≠ 0 := hdy
      have heval := eval_polyMeetXVsPt
        (fun i => (![b, c, d, e, a] i).eval t) hden
      rw [heval] at hpoly
      have hscaled := hpoly.1
      have hpos : 0 < (homMeet (b.eval t) (c.eval t) (d.eval t) (e.eval t)).2.2 ^ 2 :=
        sq_pos_of_ne_zero hden
      have hcancel := hasSign_mul_pos_cancel hscaled hpos
      have hrev := hasSign_swapOrdering_neg hcancel
      simpa [symCmpX, SymX.evalX, swapOrdering, div_eq_mul_inv] using hrev
  | meet a b c d =>
    cases y with
    | point e =>
      have ha : a ∈ activePool U := hx a (by simp)
      have hb : b ∈ activePool U := hx b (by simp)
      have hc : c ∈ activePool U := hx c (by simp)
      have hd : d ∈ activePool U := hx d (by simp)
      have he : e ∈ activePool U := hy e (by simp)
      have hpoly := hmeet5 ![a, b, c, d, e]
        (by intro i; fin_cases i <;> assumption)
      have hden : (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2 ≠ 0 := hdx
      have heval := eval_polyMeetXVsPt
        (fun i => (![a, b, c, d, e] i).eval t) hden
      rw [heval] at hpoly
      have hscaled := hpoly.1
      have hpos : 0 < (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2 ^ 2 :=
        sq_pos_of_ne_zero hden
      exact hasSign_mul_pos_cancel hscaled hpos
    | meet e f g h =>
      have ha : a ∈ activePool U := hx a (by simp)
      have hb : b ∈ activePool U := hx b (by simp)
      have hc : c ∈ activePool U := hx c (by simp)
      have hd : d ∈ activePool U := hx d (by simp)
      have he : e ∈ activePool U := hy e (by simp)
      have hf : f ∈ activePool U := hy f (by simp)
      have hg : g ∈ activePool U := hy g (by simp)
      have hh : h ∈ activePool U := hy h (by simp)
      have hpoly := hmeet8 ![a, b, c, d, e, f, g, h]
        (by intro i; fin_cases i <;> assumption)
      have hden1 : (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2 ≠ 0 := hdx
      have hden2 : (homMeet (e.eval t) (f.eval t) (g.eval t) (h.eval t)).2.2 ≠ 0 := hdy
      have heval := eval_polyMeetCmpX
        (fun i => (![a, b, c, d, e, f, g, h] i).eval t) hden1 hden2
      rw [heval] at hpoly
      let w1 := (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2
      let w2 := (homMeet (e.eval t) (f.eval t) (g.eval t) (h.eval t)).2.2
      let x1 := (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).1 / w1
      let x2 := (homMeet (e.eval t) (f.eval t) (g.eval t) (h.eval t)).1 / w2
      have hscaled : HasSign (decidePred polyMeetCmpX ![a, b, c, d, e, f, g, h])
          ((x1 - x2) * (w1 * w2) ^ 2) := by
        simpa [x1, x2, w1, w2] using hpoly.1
      have hw : w1 * w2 ≠ 0 := mul_ne_zero hden1 hden2
      have hpos : 0 < (w1 * w2) ^ 2 := sq_pos_of_ne_zero hw
      have hcancel := hasSign_mul_pos_cancel hscaled hpos
      simpa [symCmpX, SymX.evalX, x1, x2, w1, w2] using hcancel

/-- The list-level algorithm whose finite geometric specification is proved in
`DCH.Merger.CreateShortcuts`.  The physical `F = 10` representation is kept
out of this alias so callers can state and reuse the existing exact theorem. -/
def createShortcutsSym (guards : List Overlay.CutGuard) (markers vertices : List Point)
    (gaps : List (ℝ × ℝ)) : DCH.Merger.CreateShortcuts.Result :=
  DCH.Merger.CreateShortcuts.create guards markers vertices gaps

abbrev createShortcutsSym_correct := @DCH.Merger.CreateShortcuts.create_correct

/-! ### Physical symbolic-coordinate rows and comparison routine -/

open DCH.Merger.Physical.BridgeCode
open DCH.Perturb.Sparse.Physical (encode)

/-- A physical tagged point occupies a single ten-field row. -/
def TaggedPointRow (h : HeapFrame.Rows 10) (a : ℕ) (p : TaggedPoint) : Prop :=
  ∃ row, h.lookup a = some row ∧
    row 0 = .scalar p.pt.1 ∧ row 1 = .scalar p.pt.2 ∧
    row 2 = .scalar (p.tag.code : ℝ)

/-- A symbolic x-coordinate is either a pointer to a tagged point or a kind-1
row containing four pointers to the points defining a meet. -/
def SymXRow (h : HeapFrame.Rows 10) (a : ℕ) : SymX → Prop
  | .point p =>
      ∃ row pa, h.lookup a = some row ∧ row 0 = .scalar 0 ∧
        row 1 = .ptr pa ∧ TaggedPointRow h pa p
  | .meet p0 p1 p2 p3 =>
      ∃ row a0 a1 a2 a3, h.lookup a = some row ∧ row 0 = .scalar 1 ∧
        row 1 = .ptr a0 ∧ row 2 = .ptr a1 ∧ row 3 = .ptr a2 ∧
        row 4 = .ptr a3 ∧ TaggedPointRow h a0 p0 ∧
        TaggedPointRow h a1 p1 ∧ TaggedPointRow h a2 p2 ∧
        TaggedPointRow h a3 p3

abbrev symCmpXRegs : ℕ :=
  16 + predRegs polyCmpX + predRegs polyMeetXVsPt + predRegs polyMeetCmpX

def symReg (n : ℕ) (h : n < symCmpXRegs) : Fin symCmpXRegs := ⟨n, h⟩

def regLeft : Fin symCmpXRegs := symReg 0 (by dsimp [symCmpXRegs]; omega)
def regRight : Fin symCmpXRegs := symReg 1 (by dsimp [symCmpXRegs]; omega)
def regOut : Fin symCmpXRegs := symReg 2 (by dsimp [symCmpXRegs]; omega)
def regZero : Fin symCmpXRegs := symReg 3 (by dsimp [symCmpXRegs]; omega)
def regOne : Fin symCmpXRegs := symReg 4 (by dsimp [symCmpXRegs]; omega)
def regLeftKind : Fin symCmpXRegs := symReg 5 (by dsimp [symCmpXRegs]; omega)
def regRightKind : Fin symCmpXRegs := symReg 6 (by dsimp [symCmpXRegs]; omega)
def regPtr0 : Fin symCmpXRegs := symReg 7 (by dsimp [symCmpXRegs]; omega)
def regPtr1 : Fin symCmpXRegs := symReg 8 (by dsimp [symCmpXRegs]; omega)
def regPtr2 : Fin symCmpXRegs := symReg 9 (by dsimp [symCmpXRegs]; omega)
def regPtr3 : Fin symCmpXRegs := symReg 10 (by dsimp [symCmpXRegs]; omega)
def regPtr4 : Fin symCmpXRegs := symReg 11 (by dsimp [symCmpXRegs]; omega)
def regPtr5 : Fin symCmpXRegs := symReg 12 (by dsimp [symCmpXRegs]; omega)
def regPtr6 : Fin symCmpXRegs := symReg 13 (by dsimp [symCmpXRegs]; omega)
def regPtr7 : Fin symCmpXRegs := symReg 14 (by dsimp [symCmpXRegs]; omega)

def cmpXMap : Fin (predRegs polyCmpX) ↪ Fin symCmpXRegs :=
  (Fin.natAddEmb 16).trans (Fin.castLEEmb (by dsimp [symCmpXRegs]; omega))

def meetXVsPtMap : Fin (predRegs polyMeetXVsPt) ↪ Fin symCmpXRegs :=
  (Fin.natAddEmb (16 + predRegs polyCmpX)).trans
    (Fin.castLEEmb (by dsimp [symCmpXRegs]; omega))

def meetCmpXMap : Fin (predRegs polyMeetCmpX) ↪ Fin symCmpXRegs :=
  (Fin.natAddEmb (16 + predRegs polyCmpX + predRegs polyMeetXVsPt)).trans
    (Fin.castLEEmb (by dsimp [symCmpXRegs]; omega))

def cmpXArg (i : Fin 2) (j : Fin 3) : Fin symCmpXRegs :=
  cmpXMap (if j.val = 0 then argXReg i else if j.val = 1 then argYReg i else argTagReg i)

def meetXArg (i : Fin 5) (j : Fin 3) : Fin symCmpXRegs :=
  meetXVsPtMap (if j.val = 0 then argXReg i else if j.val = 1 then argYReg i else argTagReg i)

def meetCmpXArg (i : Fin 8) (j : Fin 3) : Fin symCmpXRegs :=
  meetCmpXMap (if j.val = 0 then argXReg i else if j.val = 1 then argYReg i else argTagReg i)

private theorem cmpXMap_val (r : Fin (predRegs polyCmpX)) :
    (cmpXMap r).val = 16 + r.val := by
  change (Fin.natAdd 16 r).val = 16 + r.val
  simp [Fin.val_natAdd]

private theorem cmpXMap_high (r : Fin (predRegs polyCmpX)) : 16 ≤ (cmpXMap r).val := by
  rw [cmpXMap_val]
  omega

private theorem meetXVsPtMap_val (r : Fin (predRegs polyMeetXVsPt)) :
    (meetXVsPtMap r).val = 16 + predRegs polyCmpX + r.val := by
  change (Fin.natAdd (16 + predRegs polyCmpX) r).val = _
  simp [Fin.val_natAdd]

private theorem meetCmpXMap_val (r : Fin (predRegs polyMeetCmpX)) :
    (meetCmpXMap r).val =
      16 + predRegs polyCmpX + predRegs polyMeetXVsPt + r.val := by
  change (Fin.natAdd (16 + predRegs polyCmpX + predRegs polyMeetXVsPt) r).val = _
  simp [Fin.val_natAdd]

private theorem cmpXMap_high₂ (r : Fin (predRegs polyMeetXVsPt)) :
    16 ≤ (meetXVsPtMap r).val := by
  rw [meetXVsPtMap_val]
  omega

private theorem cmpXMap_high₃ (r : Fin (predRegs polyMeetCmpX)) :
    16 ≤ (meetCmpXMap r).val := by
  rw [meetCmpXMap_val]
  omega

private theorem symUpdateHigh_preservesLow {f : Fin symCmpXRegs → Word}
    {low : Fin symCmpXRegs} (hlow : low.val < 16)
    (r : Fin (predRegs polyCmpX)) (w : Word) :
    Function.update f (cmpXMap r) w low = f low := by
  apply Function.update_of_ne
  intro heq
  have hv := congrArg Fin.val heq
  have hr := cmpXMap_high r
  omega

private theorem symUpdateCmpX_preservesLeft {f : Fin symCmpXRegs → Word}
    {r : Fin (predRegs polyCmpX)} {w : Word} :
    Function.update f (cmpXMap r) w regLeft = f regLeft :=
  symUpdateHigh_preservesLow (by norm_num [regLeft, symReg]) r w

private theorem symUpdateCmpX_preservesRight {f : Fin symCmpXRegs → Word}
    {r : Fin (predRegs polyCmpX)} {w : Word} :
    Function.update f (cmpXMap r) w regRight = f regRight :=
  symUpdateHigh_preservesLow (by norm_num [regRight, symReg]) r w

def symPredCall {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (negate : Bool) : Routine symCmpXRegs 10 :=
  Routine.seq regOut (RegisterMap.program (predRoutine P) ι)
    ((if negate then Assignment.arithmetic .sub regZero (ι outReg) regOut
      else Assignment.copy (ι outReg) regOut).routine 10)

private theorem symPredCall_runs {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs)
    (bankHigh : ∀ r, 16 ≤ (ι r).val) (negate : Bool)
    (args : Fin k → TaggedPoint) (s : Store symCmpXRegs 10)
    (hargs : ArgsLoaded
      (by dsimp [predRegs]; omega)
      args (RegisterMap.gather ι s)) (hzero : s.reg regZero = .scalar 0) :
    ∃ t, (symPredCall ι negate).Runs s t (predClock P + 2) s.size ∧
      t.heap = s.heap ∧ t.reg regLeft = s.reg regLeft ∧
      t.reg regRight = s.reg regRight ∧
      t.reg regOut = .scalar
        (if negate then 0 - encode (decidePred P args) else encode (decidePred P args)) := by
  let base := RegisterMap.gather ι s
  obtain ⟨v0, hr0, hh0, _, hout0⟩ := predRoutine_runs P args base hargs
  have hrunEmbed := RegisterMap.runs (predRoutine P) ι s.reg hr0
  rw [RegisterMap.store_gather] at hrunEmbed
  let v := RegisterMap.store ι s.reg v0
  have hleftOutside : ∀ r, ι r ≠ regLeft := by
    intro r heq
    have hv := congrArg Fin.val heq
    have hr := bankHigh r
    have hleftVal : regLeft.val = 0 := rfl
    omega
  have hrightOutside : ∀ r, ι r ≠ regRight := by
    intro r heq
    have hv := congrArg Fin.val heq
    have hr := bankHigh r
    have hrightVal : regRight.val = 1 := rfl
    omega
  have hzeroOutside : ∀ r, ι r ≠ regZero := by
    intro r heq
    have hv := congrArg Fin.val heq
    have hr := bankHigh r
    have hzeroVal : regZero.val = 3 := rfl
    omega
  have hleftV : v.reg regLeft = s.reg regLeft := by
    change RegisterMap.words ι s.reg v0.reg regLeft = s.reg regLeft
    rw [RegisterMap.outside ι s.reg v0.reg hleftOutside]
  have hrightV : v.reg regRight = s.reg regRight := by
    change RegisterMap.words ι s.reg v0.reg regRight = s.reg regRight
    rw [RegisterMap.outside ι s.reg v0.reg hrightOutside]
  have hzeroV : v.reg regZero = .scalar 0 := by
    rw [show v.reg regZero = s.reg regZero from by
      change RegisterMap.words ι s.reg v0.reg regZero = s.reg regZero
      rw [RegisterMap.outside ι s.reg v0.reg hzeroOutside], hzero]
  have hheapV : v.heap = s.heap := by
    change v0.heap = s.heap
    rw [hh0]
    rfl
  have houtV : v.reg (ι outReg) = .scalar (encode (decidePred P args)) := by
    simp [v, RegisterMap.store, hout0]
  cases negate with
  | false =>
    let w := v.put regOut (v.reg (ι outReg))
    have hcopy : (Assignment.copy (ι outReg) regOut).routine 10 |>.Runs v w 1 v.size := by
      apply Assignment.runs
      simp [Assignment.eval, w, Store.put]
    have hwhole := Routine.seq_runs regOut hrunEmbed hcopy
    have hsize : v.size = s.size := congrArg (fun h => h.keys.card) hheapV
    refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
    have hbaseSize : base.size = s.size := rfl
    simpa [symPredCall, hsize, hbaseSize, Nat.add_assoc] using hwhole.mono le_rfl (by omega)
    · simp [w, Store.put, hheapV]
    · rw [show w.reg regLeft = v.reg regLeft by simp [w, Store.put, regLeft, regOut, symReg], hleftV]
    · rw [show w.reg regRight = v.reg regRight by simp [w, Store.put, regRight, regOut, symReg], hrightV]
    · simp [w, Store.put, houtV, regOut, symReg]
  | true =>
    let w := v.put regOut (.scalar (0 - encode (decidePred P args)))
    have hsub : (Assignment.arithmetic .sub regZero (ι outReg) regOut).routine 10 |>.Runs v w 1 v.size := by
      apply Assignment.runs
      simp [Assignment.eval, w, hzeroV, houtV, Store.put, Arithmetic.eval]
    have hwhole := Routine.seq_runs regOut hrunEmbed hsub
    have hsize : v.size = s.size := congrArg (fun h => h.keys.card) hheapV
    refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
    have hbaseSize : base.size = s.size := rfl
    simpa [symPredCall, hsize, hbaseSize, Nat.add_assoc] using hwhole.mono le_rfl (by omega)
    · simp [w, Store.put, hheapV]
    · rw [show w.reg regLeft = v.reg regLeft by simp [w, Store.put, regLeft, regOut, symReg], hleftV]
    · rw [show w.reg regRight = v.reg regRight by simp [w, Store.put, regRight, regOut, symReg], hrightV]
    · simp [w, Store.put, regOut, symReg]

def symScriptSeq : List (Script symCmpXRegs 10) → Script symCmpXRegs 10
  | [] => .skip
  | a :: as => .seq a (symScriptSeq as)

def symPointLoad (P : MvPolynomial (Fin k × Bool) ℝ)
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (i : Fin k) (src : Fin symCmpXRegs) :
    Script symCmpXRegs 10 :=
  loadDirectPoint src (ι (argXReg i)) (ι (argYReg i)) (ι (argTagReg i))

def symCmpXPrefix : Script symCmpXRegs 10 :=
  symScriptSeq [set regZero 0, set regOne 1,
    readF regLeft 0 regLeftKind, readF regRight 0 regRightKind]

def symCmpXPPLoads : Script symCmpXRegs 10 :=
  symScriptSeq [readF regLeft 1 regPtr0, readF regRight 1 regPtr1,
    symPointLoad polyCmpX cmpXMap 0 regPtr0,
    symPointLoad polyCmpX cmpXMap 1 regPtr1]

def symCmpXMPLoads : Script symCmpXRegs 10 :=
  symScriptSeq [readF regLeft 1 regPtr0, readF regLeft 2 regPtr1,
    readF regLeft 3 regPtr2, readF regLeft 4 regPtr3,
    readF regRight 1 regPtr4,
    symPointLoad polyMeetXVsPt meetXVsPtMap 0 regPtr0,
    symPointLoad polyMeetXVsPt meetXVsPtMap 1 regPtr1,
    symPointLoad polyMeetXVsPt meetXVsPtMap 2 regPtr2,
    symPointLoad polyMeetXVsPt meetXVsPtMap 3 regPtr3,
    symPointLoad polyMeetXVsPt meetXVsPtMap 4 regPtr4]

def symCmpXPMLoads : Script symCmpXRegs 10 :=
  symScriptSeq [readF regRight 1 regPtr0, readF regRight 2 regPtr1,
    readF regRight 3 regPtr2, readF regRight 4 regPtr3,
    readF regLeft 1 regPtr4,
    symPointLoad polyMeetXVsPt meetXVsPtMap 0 regPtr0,
    symPointLoad polyMeetXVsPt meetXVsPtMap 1 regPtr1,
    symPointLoad polyMeetXVsPt meetXVsPtMap 2 regPtr2,
    symPointLoad polyMeetXVsPt meetXVsPtMap 3 regPtr3,
    symPointLoad polyMeetXVsPt meetXVsPtMap 4 regPtr4]

def symCmpXMMLoads : Script symCmpXRegs 10 :=
  symScriptSeq [readF regLeft 1 regPtr0, readF regLeft 2 regPtr1,
    readF regLeft 3 regPtr2, readF regLeft 4 regPtr3,
    readF regRight 1 regPtr4, readF regRight 2 regPtr5,
    readF regRight 3 regPtr6, readF regRight 4 regPtr7,
    symPointLoad polyMeetCmpX meetCmpXMap 0 regPtr0,
    symPointLoad polyMeetCmpX meetCmpXMap 1 regPtr1,
    symPointLoad polyMeetCmpX meetCmpXMap 2 regPtr2,
    symPointLoad polyMeetCmpX meetCmpXMap 3 regPtr3,
    symPointLoad polyMeetCmpX meetCmpXMap 4 regPtr4,
    symPointLoad polyMeetCmpX meetCmpXMap 5 regPtr5,
    symPointLoad polyMeetCmpX meetCmpXMap 6 regPtr6,
    symPointLoad polyMeetCmpX meetCmpXMap 7 regPtr7]

def symCmpXPPCase : Routine symCmpXRegs 10 :=
  Routine.seq regOut (symCmpXPPLoads.code regOut) (symPredCall cmpXMap false)

def symCmpXMPCase : Routine symCmpXRegs 10 :=
  Routine.seq regOut (symCmpXMPLoads.code regOut) (symPredCall meetXVsPtMap false)

def symCmpXPMCase : Routine symCmpXRegs 10 :=
  Routine.seq regOut (symCmpXPMLoads.code regOut) (symPredCall meetXVsPtMap true)

def symCmpXMMCase : Routine symCmpXRegs 10 :=
  Routine.seq regOut (symCmpXMMLoads.code regOut) (symPredCall meetCmpXMap false)

def symCmpXDispatch : Routine symCmpXRegs 10 :=
  Routine.branch (.equal regLeftKind regZero)
    (Routine.branch (.equal regRightKind regZero) symCmpXPPCase symCmpXPMCase)
    (Routine.branch (.equal regRightKind regZero) symCmpXMPCase symCmpXMMCase)

/-- The total F=10 comparison program. Its two input pointers and all other
registers outside the private work banks are preserved; it performs reads only. -/
def symCmpXRoutine : Routine symCmpXRegs 10 :=
  Routine.seq regOut (symCmpXPrefix.code regOut) symCmpXDispatch

def symCmpXCaseClock (c : ℕ) (P : MvPolynomial (Fin k × Bool) ℝ) : ℕ :=
  c + predClock P + 3

def symCmpXClock : ℕ :=
  symCmpXPrefix.cost + 2 +
    max (1 + max (symCmpXCaseClock symCmpXPPLoads.cost polyCmpX)
                   (symCmpXCaseClock symCmpXPMLoads.cost polyMeetXVsPt))
        (1 + max (symCmpXCaseClock symCmpXMPLoads.cost polyMeetXVsPt)
                   (symCmpXCaseClock symCmpXMMLoads.cost polyMeetCmpX))

private theorem encode_swapOrdering (o : Ordering) :
    encode (swapOrdering o) = (0 : ℝ) - encode o := by
  cases o <;> simp [swapOrdering, encode]


private theorem symReadExec {s : Store R 10} {base dst : Fin R} {a : ℕ}
    {row : Fin 10 → Word} {f : Fin 10}
    (hptr : s.reg base = .ptr a) (hlk : s.heap.lookup a = some row) :
    (readF base f dst).exec s = some (s.put dst (row f)) := by
  simp [readF, Script.exec, Atom.exec, hptr, hlk, Store.put]

private theorem symDirectExec {s : Store R 10} {src rx ry rt : Fin R}
    {a : ℕ} {row : Fin 10 → Word} {p : TaggedPoint}
    (hsrcx : src ≠ rx) (hsrcy : src ≠ ry)
    (hptr : s.reg src = .ptr a) (hlk : s.heap.lookup a = some row)
    (hx : row 0 = .scalar p.pt.1) (hy : row 1 = .scalar p.pt.2)
    (ht : row 2 = .scalar (p.tag.code : ℝ)) :
    (loadDirectPoint src rx ry rt).exec s =
      some (((s.put rx (.scalar p.pt.1)).put ry (.scalar p.pt.2)).put rt
        (.scalar (p.tag.code : ℝ))) := by
  simp [loadDirectPoint, readF, Script.exec, Atom.exec, hptr, hlk, hx, hy, ht,
    Store.put, Function.update_of_ne hsrcx, Function.update_of_ne hsrcy]

private theorem symCmpXPPLoads_ok {s : Store symCmpXRegs 10} {u v : ℕ}
    {p q : TaggedPoint} (hl : SymXRow s.heap u (.point p))
    (hr : SymXRow s.heap v (.point q))
    (hleft : s.reg regLeft = .ptr u) (hright : s.reg regRight = .ptr v) :
    ∃ m, symCmpXPPLoads.exec s = some m ∧ m.heap = s.heap ∧
      ArgsLoaded (by change 7 ≤ predRegs polyCmpX; dsimp [predRegs]; omega)
        (fun i : Fin 2 => if i.val = 0 then p else q) (RegisterMap.gather cmpXMap m) ∧
      m.reg regLeft = s.reg regLeft ∧ m.reg regRight = s.reg regRight := by
  rcases hl with ⟨ul, pa, hul, hul0, hul1, hpa⟩
  rcases hr with ⟨vr, pb, hvr, hvr0, hvr1, hpb⟩
  rcases hpa with ⟨pra, hpra, hpx, hpy, hpt⟩
  rcases hpb with ⟨prb, hprb, hqx, hqy, hqt⟩
  let s1 := s.put regPtr0 (.ptr pa)
  let s2 := s1.put regPtr1 (.ptr pb)
  let s3 := s2.put (cmpXMap (argXReg (P := polyCmpX) 0)) (.scalar p.pt.1)
  let s4 := s3.put (cmpXMap (argYReg (P := polyCmpX) 0)) (.scalar p.pt.2)
  let s5 := s4.put (cmpXMap (argTagReg (P := polyCmpX) 0)) (.scalar (p.tag.code : ℝ))
  let s6 := s5.put (cmpXMap (argXReg (P := polyCmpX) 1)) (.scalar q.pt.1)
  let s7 := s6.put (cmpXMap (argYReg (P := polyCmpX) 1)) (.scalar q.pt.2)
  let m := s7.put (cmpXMap (argTagReg (P := polyCmpX) 1)) (.scalar (q.tag.code : ℝ))
  have h1 : (readF regLeft 1 regPtr0).exec s = some s1 := by
    simpa [s1, hul1] using
      (symReadExec (base := regLeft) (dst := regPtr0) (f := 1) hleft hul)
  have hright1 : s1.reg regRight = .ptr v := by
    simpa [s1, Store.put, regPtr0, regRight, symReg] using hright
  have h2 : (readF regRight 1 regPtr1).exec s1 = some s2 := by
    simpa [s2, hvr1] using
      (symReadExec (base := regRight) (dst := regPtr1) (f := 1) hright1 hvr)
  have hptr01 : regPtr0 ≠ regPtr1 := by decide
  have hptrA : s2.reg regPtr0 = .ptr pa := by
    change Function.update (Function.update s.reg regPtr0 (.ptr pa)) regPtr1 (.ptr pb)
      regPtr0 = .ptr pa
    rw [Function.update_of_ne hptr01, Function.update_self]
  have h3 : (symPointLoad polyCmpX cmpXMap 0 regPtr0).exec s2 = some s5 := by
    simpa [symPointLoad, s3, s4, s5] using symDirectExec
      (by decide) (by decide)
      hptrA hpra hpx hpy hpt
  have hptrB : s5.reg regPtr1 = .ptr pb := by
    have hmx : regPtr1 ≠ cmpXMap (argXReg (P := polyCmpX) 0) := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [cmpXMap_val] at hv
      norm_num [regPtr1, symReg, argXReg] at hv
    have hmy : regPtr1 ≠ cmpXMap (argYReg (P := polyCmpX) 0) := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [cmpXMap_val] at hv
      norm_num [regPtr1, symReg, argYReg] at hv
    have hmt : regPtr1 ≠ cmpXMap (argTagReg (P := polyCmpX) 0) := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [cmpXMap_val] at hv
      norm_num [regPtr1, symReg, argTagReg] at hv
    change Function.update (Function.update (Function.update
      (Function.update (Function.update s.reg regPtr0 (.ptr pa)) regPtr1 (.ptr pb))
        (cmpXMap (argXReg (P := polyCmpX) 0)) (.scalar p.pt.1))
      (cmpXMap (argYReg (P := polyCmpX) 0)) (.scalar p.pt.2))
      (cmpXMap (argTagReg (P := polyCmpX) 0)) (.scalar (p.tag.code : ℝ)) regPtr1 = .ptr pb
    simp only [Function.update_of_ne hmx, Function.update_of_ne hmy,
      Function.update_of_ne hmt, Function.update_self]
  have h4 : (symPointLoad polyCmpX cmpXMap 1 regPtr1).exec s5 = some m := by
    simpa [symPointLoad, s6, s7, m] using symDirectExec
      (by decide) (by decide)
      hptrB hprb hqx hqy hqt
  have hrun : symCmpXPPLoads.exec s = some m := by
    simp [symCmpXPPLoads, symScriptSeq, Script.exec, h1, h2, h3, h4]
  refine ⟨m, hrun, ?_, ?_, ?_, ?_⟩
  · simp [m, s7, s6, s5, s4, s3, s2, s1, Store.put]
  · intro i
    fin_cases i <;>
      simp [RegisterMap.gather, m, s7, s6, s5, s4, s3, s2, s1,
        Store.put, argXReg, argYReg, argTagReg, Fin.ext_iff]
  · have hL0 : regLeft ≠ regPtr0 := by decide
    have hL1 : regLeft ≠ regPtr1 := by decide
    dsimp [m, s7, s6, s5, s4, s3, s2, s1, Store.put]
    simp only [symUpdateCmpX_preservesLeft,
      Function.update_of_ne hL1, Function.update_of_ne hL0]
  · have hR0 : regRight ≠ regPtr0 := by decide
    have hR1 : regRight ≠ regPtr1 := by decide
    dsimp [m, s7, s6, s5, s4, s3, s2, s1, Store.put]
    simp only [symUpdateCmpX_preservesRight,
      Function.update_of_ne hR1, Function.update_of_ne hR0]

private theorem symPointLoad_preserves {f : Fin symCmpXRegs → Word}
    {r : Fin symCmpXRegs} (hr : r.val < 16)
    (P : MvPolynomial (Fin k × Bool) ℝ) (ι : Fin (predRegs P) ↪ Fin symCmpXRegs)
    (bankHigh : ∀ j, 16 ≤ (ι j).val) (j : Fin (predRegs P)) (w : Word) :
    Function.update f (ι j) w r = f r := by
  apply Function.update_of_ne
  intro heq
  have hv := congrArg Fin.val heq
  have hb := bankHigh j
  omega

def symXKind : SymX → ℝ
  | .point _ => 0
  | .meet _ _ _ _ => 1

private theorem symCmpXPrefix_rows_exec {s : Store symCmpXRegs 10}
    {u v : ℕ} {rowL rowR : Fin 10 → Word}
    (hleft : s.reg regLeft = .ptr u) (hright : s.reg regRight = .ptr v)
    (hL : s.heap.lookup u = some rowL) (hR : s.heap.lookup v = some rowR) :
    ∃ m, symCmpXPrefix.exec s = some m ∧ m.heap = s.heap ∧
      m.reg regZero = .scalar 0 ∧ m.reg regLeftKind = rowL 0 ∧
      m.reg regRightKind = rowR 0 ∧
      m.reg regLeft = s.reg regLeft ∧ m.reg regRight = s.reg regRight := by
  let s0 := s.put regZero (.scalar 0)
  let s1 := s0.put regOne (.scalar 1)
  let s2 := s1.put regLeftKind (rowL 0)
  let m := s2.put regRightKind (rowR 0)
  have hleftS1 : s1.reg regLeft = s.reg regLeft := by
    change Function.update (Function.update s.reg regZero (.scalar 0))
      regOne (.scalar 1) regLeft = s.reg regLeft
    rw [Function.update_of_ne (by decide : regLeft ≠ regOne)]
    rw [Function.update_of_ne (by decide : regLeft ≠ regZero)]
  have hrightS2 : s2.reg regRight = s.reg regRight := by
    change Function.update (Function.update (Function.update s.reg regZero (.scalar 0))
      regOne (.scalar 1)) regLeftKind (rowL 0) regRight = s.reg regRight
    rw [Function.update_of_ne (by decide : regRight ≠ regLeftKind)]
    rw [Function.update_of_ne (by decide : regRight ≠ regOne)]
    rw [Function.update_of_ne (by decide : regRight ≠ regZero)]
  have hset0 : (DCH.Merger.Physical.BridgeCode.set regZero 0).exec s = some s0 := by
    rfl
  have hset1 : (DCH.Merger.Physical.BridgeCode.set regOne 1).exec s0 = some s1 := by
    rfl
  have hreadL : (readF regLeft 0 regLeftKind).exec s1 = some s2 := by
    simpa [s2] using symReadExec (hleftS1.trans hleft) hL
  have hreadR : (readF regRight 0 regRightKind).exec s2 = some m := by
    simpa [m] using symReadExec (hrightS2.trans hright) hR
  have hexec : symCmpXPrefix.exec s = some m := by
    simp [symCmpXPrefix, symScriptSeq, Script.exec, hset0, hset1, hreadL, hreadR]
  refine ⟨m, ?_⟩
  refine ⟨hexec, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change Function.update (Function.update (Function.update (Function.update s.reg
      regZero (.scalar 0)) regOne (.scalar 1)) regLeftKind (rowL 0))
      regRightKind (rowR 0) regZero = .scalar 0
    simp only [Function.update_of_ne (by decide : regZero ≠ regRightKind),
      Function.update_of_ne (by decide : regZero ≠ regLeftKind),
      Function.update_of_ne (by decide : regZero ≠ regOne), Function.update_self]
  · change Function.update (Function.update (Function.update (Function.update s.reg
      regZero (.scalar 0)) regOne (.scalar 1)) regLeftKind (rowL 0))
      regRightKind (rowR 0) regLeftKind = rowL 0
    simp only [Function.update_of_ne (by decide : regLeftKind ≠ regRightKind),
      Function.update_self]
  · change Function.update (Function.update (Function.update (Function.update s.reg
      regZero (.scalar 0)) regOne (.scalar 1)) regLeftKind (rowL 0))
      regRightKind (rowR 0) regRightKind = rowR 0
    exact Function.update_self ..
  · change Function.update (Function.update (Function.update (Function.update s.reg
      regZero (.scalar 0)) regOne (.scalar 1)) regLeftKind (rowL 0))
      regRightKind (rowR 0) regLeft = s.reg regLeft
    rw [Function.update_of_ne (by decide : regLeft ≠ regRightKind)]
    exact hleftS1
  · change Function.update (Function.update (Function.update (Function.update s.reg
      regZero (.scalar 0)) regOne (.scalar 1)) regLeftKind (rowL 0))
      regRightKind (rowR 0) regRight = s.reg regRight
    rw [Function.update_of_ne (by decide : regRight ≠ regRightKind)]
    exact hrightS2

theorem symCmpXPrefix_exec {s : Store symCmpXRegs 10} {u v : ℕ}
    {x y : SymX} (hl : SymXRow s.heap u x) (hr : SymXRow s.heap v y)
    (hleft : s.reg regLeft = .ptr u) (hright : s.reg regRight = .ptr v) :
    ∃ m, symCmpXPrefix.exec s = some m ∧ m.heap = s.heap ∧
      m.reg regZero = .scalar 0 ∧ m.reg regLeftKind = .scalar (symXKind x) ∧
      m.reg regRightKind = .scalar (symXKind y) ∧
      m.reg regLeft = s.reg regLeft ∧ m.reg regRight = s.reg regRight := by
  cases x with
  | point p =>
    rcases hl with ⟨rowL, a, hL, kL, _, _⟩
    cases y with
    | point q =>
      rcases hr with ⟨rowR, b, hR, kR, _, _⟩
      obtain ⟨m, hm, hh, hz, hkl, hkr, hleft', hright'⟩ :=
        symCmpXPrefix_rows_exec hleft hright hL hR
      exact ⟨m, hm, hh, hz, by simpa [symXKind, kL] using hkl,
        by simpa [symXKind, kR] using hkr, hleft', hright'⟩
    | meet a b c d =>
      rcases hr with ⟨rowR, r0, r1, r2, r3, hR, kR, _, _, _, _, _, _, _, _⟩
      obtain ⟨m, hm, hh, hz, hkl, hkr, hleft', hright'⟩ :=
        symCmpXPrefix_rows_exec hleft hright hL hR
      exact ⟨m, hm, hh, hz, by simpa [symXKind, kL] using hkl,
        by simpa [symXKind, kR] using hkr, hleft', hright'⟩
  | meet a b c d =>
    rcases hl with ⟨rowL, l0, l1, l2, l3, hL, kL, _, _, _, _, _, _, _, _⟩
    cases y with
    | point q =>
      rcases hr with ⟨rowR, e, hR, kR, _, _⟩
      obtain ⟨m, hm, hh, hz, hkl, hkr, hleft', hright'⟩ :=
        symCmpXPrefix_rows_exec hleft hright hL hR
      exact ⟨m, hm, hh, hz, by simpa [symXKind, kL] using hkl,
        by simpa [symXKind, kR] using hkr, hleft', hright'⟩
    | meet e f g h =>
      rcases hr with ⟨rowR, r0, r1, r2, r3, hR, kR, _, _, _, _, _, _, _, _⟩
      obtain ⟨m, hm, hh, hz, hkl, hkr, hleft', hright'⟩ :=
        symCmpXPrefix_rows_exec hleft hright hL hR
      exact ⟨m, hm, hh, hz, by simpa [symXKind, kL] using hkl,
        by simpa [symXKind, kR] using hkr, hleft', hright'⟩

private theorem symPointLoad_exec {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs)
    (bankHigh : ∀ j, 16 ≤ (ι j).val) (src : Fin symCmpXRegs)
    (hsrc : src.val < 16) (i : Fin k)
    {s : Store symCmpXRegs 10} {a : ℕ} {row : Fin 10 → Word} {p : TaggedPoint}
    (hptr : s.reg src = .ptr a) (hlk : s.heap.lookup a = some row)
    (hx : row 0 = .scalar p.pt.1) (hy : row 1 = .scalar p.pt.2)
    (ht : row 2 = .scalar (p.tag.code : ℝ)) :
    ∃ m, (symPointLoad P ι i src).exec s = some m ∧
      m = (((s.put (ι (argXReg i)) (.scalar p.pt.1)).put
        (ι (argYReg i)) (.scalar p.pt.2)).put
        (ι (argTagReg i)) (.scalar (p.tag.code : ℝ))) := by
  have hsrcX : src ≠ ι (argXReg i) := by
    intro heq
    have hv := congrArg Fin.val heq
    have hb := bankHigh (argXReg i)
    omega
  have hsrcY : src ≠ ι (argYReg i) := by
    intro heq
    have hv := congrArg Fin.val heq
    have hb := bankHigh (argYReg i)
    omega
  have hxy : ι (argXReg i) ≠ ι (argYReg i) := by
    intro heq
    have hinj := ι.injective heq
    have hv := congrArg Fin.val hinj
    simp [argXReg, argYReg] at hv
  have hxt : ι (argXReg i) ≠ ι (argTagReg i) := by
    intro heq
    have hinj := ι.injective heq
    have hv := congrArg Fin.val hinj
    simp [argXReg, argTagReg] at hv
  have hyt : ι (argYReg i) ≠ ι (argTagReg i) := by
    intro heq
    have hinj := ι.injective heq
    have hv := congrArg Fin.val hinj
    simp [argYReg, argTagReg] at hv
  let m := (((s.put (ι (argXReg i)) (.scalar p.pt.1)).put
    (ι (argYReg i)) (.scalar p.pt.2)).put
    (ι (argTagReg i)) (.scalar (p.tag.code : ℝ)))
  have hm : (symPointLoad P ι i src).exec s = some m := by
    simpa [symPointLoad, m] using symDirectExec hsrcX hsrcY hptr hlk hx hy ht
  exact ⟨m, hm, rfl⟩

private theorem symPointLoad_state_preservesLow {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs)
    (bankHigh : ∀ j, 16 ≤ (ι j).val) (i : Fin k) (p : TaggedPoint)
    {s m : Store symCmpXRegs 10} {r : Fin symCmpXRegs} (hr : r.val < 16)
    (hm : m = (((s.put (ι (argXReg i)) (.scalar p.pt.1)).put
      (ι (argYReg i)) (.scalar p.pt.2)).put
      (ι (argTagReg i)) (.scalar (p.tag.code : ℝ)))) :
    m.reg r = s.reg r := by
  rw [hm]
  simp only [Store.put]
  rw [symPointLoad_preserves hr P ι bankHigh (argTagReg i) _]
  rw [symPointLoad_preserves hr P ι bankHigh (argYReg i) _]
  exact symPointLoad_preserves hr P ι bankHigh (argXReg i) _

def symPointLoadsScript {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (src : Fin k → Fin symCmpXRegs)
    (is : List (Fin k)) : Script symCmpXRegs 10 :=
  symScriptSeq (is.map fun i => symPointLoad P ι i (src i))

def symPointLoadsStore {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (args : Fin k → TaggedPoint)
    (s : Store symCmpXRegs 10) : List (Fin k) → Store symCmpXRegs 10
  | [] => s
  | i :: is => symPointLoadsStore ι args
      (((s.put (ι (argXReg i)) (.scalar (args i).pt.1)).put
        (ι (argYReg i)) (.scalar (args i).pt.2)).put
        (ι (argTagReg i)) (.scalar ((args i).tag.code : ℝ))) is

private def symArgReg {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (i : Fin k) (j : Fin 3) : Fin symCmpXRegs :=
  if j.val = 0 then ι (argXReg i) else if j.val = 1 then ι (argYReg i) else ι (argTagReg i)

private theorem symArgReg_injective {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) :
    Function.Injective (fun ij : Fin k × Fin 3 => symArgReg ι ij.1 ij.2) := by
  intro ij ij' heq
  rcases ij with ⟨i, j⟩
  rcases ij' with ⟨i', j'⟩
  fin_cases j <;> fin_cases j' <;>
    (have h0 := ι.injective (by simpa [symArgReg] using heq);
     have hv := congrArg Fin.val h0;
     simp [argXReg, argYReg, argTagReg] at hv;
     first | omega | exact Prod.ext (Fin.ext (by omega)) rfl)

private theorem symPointLoadsStore_preserves {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (args : Fin k → TaggedPoint)
    {s : Store symCmpXRegs 10} (is : List (Fin k)) (i : Fin k) (j : Fin 3)
    (hmiss : ∀ a ∈ is, a ≠ i) :
    (symPointLoadsStore ι args s is).reg (symArgReg ι i j) = s.reg (symArgReg ι i j) := by
  induction is generalizing s with
  | nil => rfl
  | cons a is ih =>
    have ha : a ≠ i := hmiss a List.mem_cons_self
    have htail : ∀ b ∈ is, b ≠ i := fun b hb => hmiss b (List.mem_cons_of_mem _ hb)
    have hne (q : Fin 3) : symArgReg ι i j ≠ symArgReg ι a q := by
      intro heq
      have hp := symArgReg_injective ι (a₁ := (i, j)) (a₂ := (a, q)) heq
      exact ha (congrArg Prod.fst hp).symm
    simp only [symPointLoadsStore, Store.put]
    rw [ih htail]
    dsimp only
    rw [Function.update_of_ne (by simpa [symArgReg] using (hne ⟨2, by decide⟩)),
      Function.update_of_ne (by simpa [symArgReg] using (hne ⟨1, by decide⟩)),
      Function.update_of_ne (by simpa [symArgReg] using (hne ⟨0, by decide⟩))]

private theorem symPointLoadsStore_args {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (args : Fin k → TaggedPoint)
    (s : Store symCmpXRegs 10) (is : List (Fin k)) (hnd : is.Nodup)
    (i : Fin k) (hi : i ∈ is) (j : Fin 3) :
    (symPointLoadsStore ι args s is).reg (symArgReg ι i j) =
      (if j.val = 0 then .scalar (args i).pt.1
        else if j.val = 1 then .scalar (args i).pt.2
        else .scalar ((args i).tag.code : ℝ)) := by
  induction is generalizing s with
  | nil => simp at hi
  | cons a is ih =>
    simp only [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi with hieq | hitail
    · subst a
      have hmiss : ∀ b ∈ is, b ≠ i := by
        intro b hb heq
        subst b
        exact hnd.1 hb
      have hbase :
          (((s.put (ι (argXReg i)) (.scalar (args i).pt.1)).put
            (ι (argYReg i)) (.scalar (args i).pt.2)).put
            (ι (argTagReg i)) (.scalar ((args i).tag.code : ℝ))).reg (symArgReg ι i j) =
            (if j.val = 0 then .scalar (args i).pt.1
              else if j.val = 1 then .scalar (args i).pt.2
              else .scalar ((args i).tag.code : ℝ)) := by
        fin_cases j <;> simp [symArgReg, argXReg, argYReg, argTagReg, Store.put,
          Function.update_of_ne, Function.update_self]
      change (symPointLoadsStore ι args
        (((s.put (ι (argXReg i)) (.scalar (args i).pt.1)).put
          (ι (argYReg i)) (.scalar (args i).pt.2)).put
          (ι (argTagReg i)) (.scalar ((args i).tag.code : ℝ))) is).reg
          (symArgReg ι i j) = _
      rw [symPointLoadsStore_preserves ι args is i j hmiss]
      exact hbase
    · have hneq : a ≠ i := by
        intro heq
        subst a
        exact hnd.1 hitail
      have htail := ih (s := ((s.put (ι (argXReg a)) (.scalar (args a).pt.1)).put
        (ι (argYReg a)) (.scalar (args a).pt.2)).put
        (ι (argTagReg a)) (.scalar ((args a).tag.code : ℝ))) hnd.2 hitail
      simpa [symPointLoadsStore] using htail

private theorem symPointLoads_exec {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs)
    (bankHigh : ∀ j, 16 ≤ (ι j).val) (args : Fin k → TaggedPoint)
    (src : Fin k → Fin symCmpXRegs) (addr : Fin k → ℕ)
    (is : List (Fin k)) {s : Store symCmpXRegs 10}
    (hsrcLow : ∀ i, (src i).val < 16)
    (hptr : ∀ i ∈ is, s.reg (src i) = .ptr (addr i))
    (hrows : ∀ i ∈ is, ∃ row, s.heap.lookup (addr i) = some row ∧
      row 0 = .scalar (args i).pt.1 ∧ row 1 = .scalar (args i).pt.2 ∧
      row 2 = .scalar ((args i).tag.code : ℝ)) :
    ∃ m, (symPointLoadsScript ι src is).exec s = some m ∧
      m = symPointLoadsStore ι args s is := by
  induction is generalizing s with
  | nil => exact ⟨s, rfl, rfl⟩
  | cons i is ih =>
    have hptri := hptr i List.mem_cons_self
    rcases hrows i List.mem_cons_self with ⟨row, hlk, hx, hy, ht⟩
    obtain ⟨m1, hfirst, hstate1⟩ :=
      symPointLoad_exec ι bankHigh (src i) (hsrcLow i) i hptri hlk hx hy ht
    have hptr1 : ∀ j ∈ is, m1.reg (src j) = .ptr (addr j) := by
      intro j hj
      rw [symPointLoad_state_preservesLow ι bankHigh i (args i) (hsrcLow j) hstate1]
      exact hptr j (List.mem_cons_of_mem _ hj)
    have hrows1 : ∀ j ∈ is, ∃ row, m1.heap.lookup (addr j) = some row ∧
        row 0 = .scalar (args j).pt.1 ∧ row 1 = .scalar (args j).pt.2 ∧
        row 2 = .scalar ((args j).tag.code : ℝ) := by
      intro j hj
      obtain ⟨row, hlk, hx, hy, ht⟩ := hrows j (List.mem_cons_of_mem _ hj)
      refine ⟨row, ?_, hx, hy, ht⟩
      simpa [hstate1, Store.put] using hlk
    obtain ⟨m2, hrest, hstate2⟩ := ih hptr1 hrows1
    refine ⟨m2, ?_, ?_⟩
    · change ((symPointLoad P ι i (src i)).exec s).bind
        (symScriptSeq (List.map (fun j => symPointLoad P ι j (src j)) is)).exec = some m2
      simp [hfirst]
      exact hrest
    · simpa [symPointLoadsStore, hstate1] using hstate2

private theorem symPointLoadsStore_argsLoaded {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (args : Fin k → TaggedPoint)
    (s : Store symCmpXRegs 10) :
    ArgsLoaded (by dsimp [predRegs]; omega) args
      (RegisterMap.gather ι (symPointLoadsStore ι args s (List.finRange k))) := by
  intro i
  have hi : i ∈ List.finRange k := List.mem_finRange i
  have hnd := List.nodup_finRange k
  constructor
  · exact symPointLoadsStore_args ι args s (List.finRange k) hnd i hi ⟨0, by decide⟩
  constructor
  · exact symPointLoadsStore_args ι args s (List.finRange k) hnd i hi ⟨1, by decide⟩
  exact symPointLoadsStore_args ι args s (List.finRange k) hnd i hi ⟨2, by decide⟩

private theorem symPointLoadsStore_preservesLow {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs)
    (bankHigh : ∀ j, 16 ≤ (ι j).val) (args : Fin k → TaggedPoint)
    (s : Store symCmpXRegs 10) (is : List (Fin k)) {r : Fin symCmpXRegs}
    (hr : r.val < 16) :
    (symPointLoadsStore ι args s is).reg r = s.reg r := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    have hx : r ≠ ι (argXReg i) := by
      intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argXReg i)
      omega
    have hy : r ≠ ι (argYReg i) := by
      intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argYReg i)
      omega
    have ht : r ≠ ι (argTagReg i) := by
      intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argTagReg i)
      omega
    simp only [symPointLoadsStore, Store.put]
    rw [ih]
    simp [Function.update_of_ne hx, Function.update_of_ne hy, Function.update_of_ne ht]

private theorem symPointLoadsStore_heap {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs) (args : Fin k → TaggedPoint)
    (s : Store symCmpXRegs 10) (is : List (Fin k)) :
    (symPointLoadsStore ι args s is).heap = s.heap := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simpa [symPointLoadsStore, Store.put] using ih _

private theorem symScriptSeq_append (a b : List (Script symCmpXRegs 10))
    (s : Store symCmpXRegs 10) :
    (symScriptSeq (a ++ b)).exec s = ((symScriptSeq a).exec s).bind (symScriptSeq b).exec := by
  induction a generalizing s with
  | nil => simp [symScriptSeq, Script.exec]
  | cons x xs ih =>
    simp only [List.cons_append, symScriptSeq, Script.exec]
    cases hx : x.exec s with
    | none => rfl
    | some s1 => exact ih s1

private theorem symCase_runs_generic {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin symCmpXRegs)
    (bankHigh : ∀ r, 16 ≤ (ι r).val) (negate : Bool)
    (pre : List (Script symCmpXRegs 10))
    (src : Fin k → Fin symCmpXRegs) (hsrcLow : ∀ i, (src i).val < 16)
    (args : Fin k → TaggedPoint) (addr : Fin k → ℕ)
    {s s1 : Store symCmpXRegs 10}
    (hpre : (symScriptSeq pre).exec s = some s1)
    (hs1Heap : s1.heap = s.heap)
    (hs1Left : s1.reg regLeft = s.reg regLeft)
    (hs1Right : s1.reg regRight = s.reg regRight)
    (hs1Zero : s1.reg regZero = .scalar 0)
    (hptr : ∀ i, s1.reg (src i) = .ptr (addr i))
    (hrows : ∀ i, TaggedPointRow s.heap (addr i) (args i)) :
    let loads := symScriptSeq (pre ++ (List.finRange k).map fun i => symPointLoad P ι i (src i))
    ∃ t, (Routine.seq regOut (loads.code regOut) (symPredCall ι negate)).Runs s t
        (symCmpXCaseClock loads.cost P) s.size ∧
      t.heap = s.heap ∧ t.reg regLeft = s.reg regLeft ∧ t.reg regRight = s.reg regRight ∧
      t.reg regOut = .scalar
        (if negate then 0 - encode (decidePred P args) else encode (decidePred P args)) := by
  intro loads
  obtain ⟨m, hmExec, rfl⟩ := symPointLoads_exec ι bankHigh args src addr (List.finRange k) hsrcLow
    (fun i _ => hptr i) (fun i _ => by rw [hs1Heap]; exact hrows i)
  have hloads : loads.exec s = some (symPointLoadsStore ι args s1 (List.finRange k)) := by
    dsimp [loads]
    rw [symScriptSeq_append, hpre, Option.bind_some]
    exact hmExec
  have hrun1 := loads.sound regOut hloads
  have hmHeap : (symPointLoadsStore ι args s1 (List.finRange k)).heap = s.heap := by
    rw [symPointLoadsStore_heap, hs1Heap]
  have hmLeft : (symPointLoadsStore ι args s1 (List.finRange k)).reg regLeft = s.reg regLeft := by
    rw [symPointLoadsStore_preservesLow ι bankHigh args s1 _ (by decide), hs1Left]
  have hmRight : (symPointLoadsStore ι args s1 (List.finRange k)).reg regRight = s.reg regRight := by
    rw [symPointLoadsStore_preservesLow ι bankHigh args s1 _ (by decide), hs1Right]
  have hmZero : (symPointLoadsStore ι args s1 (List.finRange k)).reg regZero = .scalar 0 := by
    rw [symPointLoadsStore_preservesLow ι bankHigh args s1 _ (by decide), hs1Zero]
  have hargs := symPointLoadsStore_argsLoaded ι args s1
  obtain ⟨t, htRun, htHeap, htLeft, htRight, htOut⟩ :=
    symPredCall_runs ι bankHigh negate args _ hargs hmZero
  have hseq := Routine.seq_runs regOut hrun1.1 htRun
  refine ⟨t, ?_, htHeap.trans hmHeap, htLeft.trans hmLeft, htRight.trans hmRight, htOut⟩
  have hsz : (symPointLoadsStore ι args s1 (List.finRange k)).size = s.size := hrun1.2
  rw [hsz] at hseq
  exact hseq.mono (by dsimp [symCmpXCaseClock]; omega) (by rw [max_self])

private theorem symCmpXPPCase_runs {u v : ℕ} {p q : TaggedPoint} {s : Store symCmpXRegs 10}
    (hl : SymXRow s.heap u (.point p)) (hr : SymXRow s.heap v (.point q))
    (hleft : s.reg regLeft = .ptr u) (hright : s.reg regRight = .ptr v)
    (hzero : s.reg regZero = .scalar 0) :
    ∃ t, symCmpXPPCase.Runs s t (symCmpXCaseClock symCmpXPPLoads.cost polyCmpX) s.size ∧
      t.heap = s.heap ∧ t.reg regLeft = .ptr u ∧ t.reg regRight = .ptr v ∧
      t.reg regOut = .scalar (encode (symCmpX (.point p) (.point q))) := by
  rcases hl with ⟨rowL, a0, hL, _, hfL1, hp0⟩
  rcases hr with ⟨rowR, a1, hR, _, hfR1, hp1⟩
  let s1 := (s.put regPtr0 (.ptr a0)).put regPtr1 (.ptr a1)
  have hpre : (symScriptSeq [readF regLeft 1 regPtr0, readF regRight 1 regPtr1]).exec s = some s1 := by
    simp [symScriptSeq, Script.exec, symReadExec, hleft, hL, hright, hR, hfL1, hfR1, s1,
      Store.put, show regRight ≠ regPtr0 by decide]
  let src : Fin 2 → Fin symCmpXRegs := fun i => if i.val = 0 then regPtr0 else regPtr1
  let args : Fin 2 → TaggedPoint := ![p, q]
  let addr : Fin 2 → ℕ := ![a0, a1]
  have h := symCase_runs_generic cmpXMap cmpXMap_high false
    [readF regLeft 1 regPtr0, readF regRight 1 regPtr1] src
    (fun i => by fin_cases i <;> decide) args addr hpre rfl
    (by simp [s1, Store.put, show regLeft ≠ regPtr0 by decide, show regLeft ≠ regPtr1 by decide])
    (by simp [s1, Store.put, show regRight ≠ regPtr0 by decide, show regRight ≠ regPtr1 by decide])
    (by simpa [s1, Store.put, show regZero ≠ regPtr0 by decide, show regZero ≠ regPtr1 by decide] using hzero)
    (fun i => by fin_cases i <;> simp [src, addr, s1, Store.put, show regPtr0 ≠ regPtr1 by decide])
    (fun i => by fin_cases i <;> simpa [args, addr] using (by first | exact hp0 | exact hp1))
  obtain ⟨t, htRun, htHeap, htL, htR, htO⟩ := h
  refine ⟨t, ?_, htHeap, htL.trans hleft, htR.trans hright, ?_⟩
  · exact htRun
  · simpa [symCmpX, args] using htO

private theorem symCmpXMPCase_runs {u v : ℕ} {a b c d q : TaggedPoint} {s : Store symCmpXRegs 10}
    (hl : SymXRow s.heap u (.meet a b c d)) (hr : SymXRow s.heap v (.point q))
    (hleft : s.reg regLeft = .ptr u) (hright : s.reg regRight = .ptr v)
    (hzero : s.reg regZero = .scalar 0) :
    ∃ t, symCmpXMPCase.Runs s t (symCmpXCaseClock symCmpXMPLoads.cost polyMeetXVsPt) s.size ∧
      t.heap = s.heap ∧ t.reg regLeft = .ptr u ∧ t.reg regRight = .ptr v ∧
      t.reg regOut = .scalar (encode (symCmpX (.meet a b c d) (.point q))) := by
  rcases hl with ⟨rowL, a0, a1, a2, a3, hL, _, hfL1, hfL2, hfL3, hfL4, hp0, hp1, hp2, hp3⟩
  rcases hr with ⟨rowR, a4, hR, _, hfR1, hp4⟩
  let s1 := ((((s.put regPtr0 (.ptr a0)).put regPtr1 (.ptr a1)).put regPtr2 (.ptr a2)).put
    regPtr3 (.ptr a3)).put regPtr4 (.ptr a4)
  have hpre : (symScriptSeq [readF regLeft 1 regPtr0, readF regLeft 2 regPtr1,
      readF regLeft 3 regPtr2, readF regLeft 4 regPtr3, readF regRight 1 regPtr4]).exec s = some s1 := by
    simp [symScriptSeq, Script.exec, symReadExec, hleft, hL, hright, hR,
      hfL1, hfL2, hfL3, hfL4, hfR1, s1, Store.put,
      show regLeft ≠ regPtr0 by decide, show regLeft ≠ regPtr1 by decide,
      show regLeft ≠ regPtr2 by decide,
      show regRight ≠ regPtr0 by decide, show regRight ≠ regPtr1 by decide,
      show regRight ≠ regPtr2 by decide, show regRight ≠ regPtr3 by decide]
  let src : Fin 5 → Fin symCmpXRegs := ![regPtr0, regPtr1, regPtr2, regPtr3, regPtr4]
  let args : Fin 5 → TaggedPoint := ![a, b, c, d, q]
  let addr : Fin 5 → ℕ := ![a0, a1, a2, a3, a4]
  have h := symCase_runs_generic meetXVsPtMap cmpXMap_high₂ false
    [readF regLeft 1 regPtr0, readF regLeft 2 regPtr1,
      readF regLeft 3 regPtr2, readF regLeft 4 regPtr3, readF regRight 1 regPtr4] src
    (fun i => by fin_cases i <;> decide) args addr hpre rfl
    (by simp [s1, Store.put, show regLeft ≠ regPtr0 by decide, show regLeft ≠ regPtr1 by decide,
      show regLeft ≠ regPtr2 by decide, show regLeft ≠ regPtr3 by decide, show regLeft ≠ regPtr4 by decide])
    (by simp [s1, Store.put, show regRight ≠ regPtr0 by decide, show regRight ≠ regPtr1 by decide,
      show regRight ≠ regPtr2 by decide, show regRight ≠ regPtr3 by decide, show regRight ≠ regPtr4 by decide])
    (by simpa [s1, Store.put, show regZero ≠ regPtr0 by decide, show regZero ≠ regPtr1 by decide,
      show regZero ≠ regPtr2 by decide, show regZero ≠ regPtr3 by decide, show regZero ≠ regPtr4 by decide] using hzero)
    (fun i => by fin_cases i <;> simp [src, addr, s1, Store.put,
      show regPtr0 ≠ regPtr1 by decide, show regPtr0 ≠ regPtr2 by decide,
      show regPtr0 ≠ regPtr3 by decide, show regPtr0 ≠ regPtr4 by decide,
      show regPtr1 ≠ regPtr2 by decide, show regPtr1 ≠ regPtr3 by decide,
      show regPtr1 ≠ regPtr4 by decide, show regPtr2 ≠ regPtr3 by decide,
      show regPtr2 ≠ regPtr4 by decide, show regPtr3 ≠ regPtr4 by decide])
    (fun i => by fin_cases i <;> simpa [args, addr] using
      (by first | exact hp0 | exact hp1 | exact hp2 | exact hp3 | exact hp4))
  obtain ⟨t, htRun, htHeap, htL, htR, htO⟩ := h
  refine ⟨t, ?_, htHeap, htL.trans hleft, htR.trans hright, ?_⟩
  · exact htRun
  · simpa [symCmpX, args] using htO

private theorem symCmpXPMCase_runs {u v : ℕ} {p a b c d : TaggedPoint} {s : Store symCmpXRegs 10}
    (hl : SymXRow s.heap u (.point p)) (hr : SymXRow s.heap v (.meet a b c d))
    (hleft : s.reg regLeft = .ptr u) (hright : s.reg regRight = .ptr v)
    (hzero : s.reg regZero = .scalar 0) :
    ∃ t, symCmpXPMCase.Runs s t (symCmpXCaseClock symCmpXPMLoads.cost polyMeetXVsPt) s.size ∧
      t.heap = s.heap ∧ t.reg regLeft = .ptr u ∧ t.reg regRight = .ptr v ∧
      t.reg regOut = .scalar (encode (symCmpX (.point p) (.meet a b c d))) := by
  rcases hl with ⟨rowL, a4, hL, _, hfL1, hp4⟩
  rcases hr with ⟨rowR, a0, a1, a2, a3, hR, _, hfR1, hfR2, hfR3, hfR4, hp0, hp1, hp2, hp3⟩
  let s1 := ((((s.put regPtr0 (.ptr a0)).put regPtr1 (.ptr a1)).put regPtr2 (.ptr a2)).put
    regPtr3 (.ptr a3)).put regPtr4 (.ptr a4)
  have hpre : (symScriptSeq [readF regRight 1 regPtr0, readF regRight 2 regPtr1,
      readF regRight 3 regPtr2, readF regRight 4 regPtr3, readF regLeft 1 regPtr4]).exec s = some s1 := by
    simp [symScriptSeq, Script.exec, symReadExec, hleft, hL, hright, hR,
      hfR1, hfR2, hfR3, hfR4, hfL1, s1, Store.put,
      show regRight ≠ regPtr0 by decide, show regRight ≠ regPtr1 by decide,
      show regRight ≠ regPtr2 by decide,
      show regLeft ≠ regPtr0 by decide, show regLeft ≠ regPtr1 by decide,
      show regLeft ≠ regPtr2 by decide, show regLeft ≠ regPtr3 by decide]
  let src : Fin 5 → Fin symCmpXRegs := ![regPtr0, regPtr1, regPtr2, regPtr3, regPtr4]
  let args : Fin 5 → TaggedPoint := ![a, b, c, d, p]
  let addr : Fin 5 → ℕ := ![a0, a1, a2, a3, a4]
  have h := symCase_runs_generic meetXVsPtMap cmpXMap_high₂ true
    [readF regRight 1 regPtr0, readF regRight 2 regPtr1,
      readF regRight 3 regPtr2, readF regRight 4 regPtr3, readF regLeft 1 regPtr4] src
    (fun i => by fin_cases i <;> decide) args addr hpre rfl
    (by simp [s1, Store.put, show regLeft ≠ regPtr0 by decide, show regLeft ≠ regPtr1 by decide,
      show regLeft ≠ regPtr2 by decide, show regLeft ≠ regPtr3 by decide, show regLeft ≠ regPtr4 by decide])
    (by simp [s1, Store.put, show regRight ≠ regPtr0 by decide, show regRight ≠ regPtr1 by decide,
      show regRight ≠ regPtr2 by decide, show regRight ≠ regPtr3 by decide, show regRight ≠ regPtr4 by decide])
    (by simpa [s1, Store.put, show regZero ≠ regPtr0 by decide, show regZero ≠ regPtr1 by decide,
      show regZero ≠ regPtr2 by decide, show regZero ≠ regPtr3 by decide, show regZero ≠ regPtr4 by decide] using hzero)
    (fun i => by fin_cases i <;> simp [src, addr, s1, Store.put,
      show regPtr0 ≠ regPtr1 by decide, show regPtr0 ≠ regPtr2 by decide,
      show regPtr0 ≠ regPtr3 by decide, show regPtr0 ≠ regPtr4 by decide,
      show regPtr1 ≠ regPtr2 by decide, show regPtr1 ≠ regPtr3 by decide,
      show regPtr1 ≠ regPtr4 by decide, show regPtr2 ≠ regPtr3 by decide,
      show regPtr2 ≠ regPtr4 by decide, show regPtr3 ≠ regPtr4 by decide])
    (fun i => by fin_cases i <;> simpa [args, addr] using
      (by first | exact hp0 | exact hp1 | exact hp2 | exact hp3 | exact hp4))
  obtain ⟨t, htRun, htHeap, htL, htR, htO⟩ := h
  refine ⟨t, ?_, htHeap, htL.trans hleft, htR.trans hright, ?_⟩
  · exact htRun
  · simpa [symCmpX, args, encode_swapOrdering] using htO

private theorem symCmpXMMCase_runs {u v : ℕ} {a b c d e f g h_ : TaggedPoint}
    {s : Store symCmpXRegs 10}
    (hl : SymXRow s.heap u (.meet a b c d)) (hr : SymXRow s.heap v (.meet e f g h_))
    (hleft : s.reg regLeft = .ptr u) (hright : s.reg regRight = .ptr v)
    (hzero : s.reg regZero = .scalar 0) :
    ∃ t, symCmpXMMCase.Runs s t (symCmpXCaseClock symCmpXMMLoads.cost polyMeetCmpX) s.size ∧
      t.heap = s.heap ∧ t.reg regLeft = .ptr u ∧ t.reg regRight = .ptr v ∧
      t.reg regOut = .scalar (encode (symCmpX (.meet a b c d) (.meet e f g h_))) := by
  rcases hl with ⟨rowL, a0, a1, a2, a3, hL, _, hfL1, hfL2, hfL3, hfL4, hp0, hp1, hp2, hp3⟩
  rcases hr with ⟨rowR, a4, a5, a6, a7, hR, _, hfR1, hfR2, hfR3, hfR4, hp4, hp5, hp6, hp7⟩
  let s1 := (((((((s.put regPtr0 (.ptr a0)).put regPtr1 (.ptr a1)).put regPtr2 (.ptr a2)).put
    regPtr3 (.ptr a3)).put regPtr4 (.ptr a4)).put regPtr5 (.ptr a5)).put
    regPtr6 (.ptr a6)).put regPtr7 (.ptr a7)
  have hpre : (symScriptSeq [readF regLeft 1 regPtr0, readF regLeft 2 regPtr1,
      readF regLeft 3 regPtr2, readF regLeft 4 regPtr3,
      readF regRight 1 regPtr4, readF regRight 2 regPtr5,
      readF regRight 3 regPtr6, readF regRight 4 regPtr7]).exec s = some s1 := by
    simp [symScriptSeq, Script.exec, symReadExec, hleft, hL, hright, hR,
      hfL1, hfL2, hfL3, hfL4, hfR1, hfR2, hfR3, hfR4, s1, Store.put,
      show regLeft ≠ regPtr0 by decide, show regLeft ≠ regPtr1 by decide,
      show regLeft ≠ regPtr2 by decide,
      show regRight ≠ regPtr0 by decide, show regRight ≠ regPtr1 by decide,
      show regRight ≠ regPtr2 by decide, show regRight ≠ regPtr3 by decide,
      show regRight ≠ regPtr4 by decide, show regRight ≠ regPtr5 by decide,
      show regRight ≠ regPtr6 by decide]
  let src : Fin 8 → Fin symCmpXRegs :=
    ![regPtr0, regPtr1, regPtr2, regPtr3, regPtr4, regPtr5, regPtr6, regPtr7]
  let args : Fin 8 → TaggedPoint := ![a, b, c, d, e, f, g, h_]
  let addr : Fin 8 → ℕ := ![a0, a1, a2, a3, a4, a5, a6, a7]
  have h := symCase_runs_generic meetCmpXMap cmpXMap_high₃ false
    [readF regLeft 1 regPtr0, readF regLeft 2 regPtr1,
      readF regLeft 3 regPtr2, readF regLeft 4 regPtr3,
      readF regRight 1 regPtr4, readF regRight 2 regPtr5,
      readF regRight 3 regPtr6, readF regRight 4 regPtr7] src
    (fun i => by fin_cases i <;> decide) args addr hpre rfl
    (by simp [s1, Store.put,
      show regLeft ≠ regPtr0 by decide, show regLeft ≠ regPtr1 by decide,
      show regLeft ≠ regPtr2 by decide, show regLeft ≠ regPtr3 by decide,
      show regLeft ≠ regPtr4 by decide, show regLeft ≠ regPtr5 by decide,
      show regLeft ≠ regPtr6 by decide, show regLeft ≠ regPtr7 by decide])
    (by simp [s1, Store.put,
      show regRight ≠ regPtr0 by decide, show regRight ≠ regPtr1 by decide,
      show regRight ≠ regPtr2 by decide, show regRight ≠ regPtr3 by decide,
      show regRight ≠ regPtr4 by decide, show regRight ≠ regPtr5 by decide,
      show regRight ≠ regPtr6 by decide, show regRight ≠ regPtr7 by decide])
    (by simpa [s1, Store.put,
      show regZero ≠ regPtr0 by decide, show regZero ≠ regPtr1 by decide,
      show regZero ≠ regPtr2 by decide, show regZero ≠ regPtr3 by decide,
      show regZero ≠ regPtr4 by decide, show regZero ≠ regPtr5 by decide,
      show regZero ≠ regPtr6 by decide, show regZero ≠ regPtr7 by decide] using hzero)
    (fun i => by fin_cases i <;> simp [src, addr, s1, Store.put,
      show regPtr0 ≠ regPtr1 by decide, show regPtr0 ≠ regPtr2 by decide,
      show regPtr0 ≠ regPtr3 by decide, show regPtr0 ≠ regPtr4 by decide,
      show regPtr0 ≠ regPtr5 by decide, show regPtr0 ≠ regPtr6 by decide,
      show regPtr0 ≠ regPtr7 by decide, show regPtr1 ≠ regPtr2 by decide,
      show regPtr1 ≠ regPtr3 by decide, show regPtr1 ≠ regPtr4 by decide,
      show regPtr1 ≠ regPtr5 by decide, show regPtr1 ≠ regPtr6 by decide,
      show regPtr1 ≠ regPtr7 by decide, show regPtr2 ≠ regPtr3 by decide,
      show regPtr2 ≠ regPtr4 by decide, show regPtr2 ≠ regPtr5 by decide,
      show regPtr2 ≠ regPtr6 by decide, show regPtr2 ≠ regPtr7 by decide,
      show regPtr3 ≠ regPtr4 by decide, show regPtr3 ≠ regPtr5 by decide,
      show regPtr3 ≠ regPtr6 by decide, show regPtr3 ≠ regPtr7 by decide,
      show regPtr4 ≠ regPtr5 by decide, show regPtr4 ≠ regPtr6 by decide,
      show regPtr4 ≠ regPtr7 by decide, show regPtr5 ≠ regPtr6 by decide,
      show regPtr5 ≠ regPtr7 by decide, show regPtr6 ≠ regPtr7 by decide])
    (fun i => by fin_cases i <;> simpa [args, addr] using
      (by first | exact hp0 | exact hp1 | exact hp2 | exact hp3 | exact hp4 | exact hp5 | exact hp6 | exact hp7))
  obtain ⟨t, htRun, htHeap, htL, htR, htO⟩ := h
  refine ⟨t, ?_, htHeap, htL.trans hleft, htR.trans hright, ?_⟩
  · exact htRun
  · simpa [symCmpX, args] using htO

theorem symCmpXRoutine_runs (u v : ℕ) (x y : SymX) (s : Store symCmpXRegs 10)
    (hl : SymXRow s.heap u x) (hr : SymXRow s.heap v y)
    (hleft : s.reg regLeft = .ptr u) (hright : s.reg regRight = .ptr v) :
    ∃ t, symCmpXRoutine.Runs s t symCmpXClock s.size ∧
      t.heap = s.heap ∧
      t.reg regLeft = .ptr u ∧
      t.reg regRight = .ptr v ∧
      t.reg regOut = .scalar (encode (symCmpX x y)) := by
  obtain ⟨m, hmExec, hmHeap, hmZero, hmKL, hmKR, hmLeft, hmRight⟩ :=
    symCmpXPrefix_exec hl hr hleft hright
  have hpre := symCmpXPrefix.sound regOut hmExec
  have hmSize : m.size = s.size := hpre.2
  have hl' : SymXRow m.heap u x := by simpa [hmHeap] using hl
  have hr' : SymXRow m.heap v y := by simpa [hmHeap] using hr
  have hmLeft' : m.reg regLeft = .ptr u := hmLeft.trans hleft
  have hmRight' : m.reg regRight = .ptr v := hmRight.trans hright
  have hdisp : ∃ t, symCmpXDispatch.Runs m t
      (1 + max (1 + max (symCmpXCaseClock symCmpXPPLoads.cost polyCmpX)
                        (symCmpXCaseClock symCmpXPMLoads.cost polyMeetXVsPt))
               (1 + max (symCmpXCaseClock symCmpXMPLoads.cost polyMeetXVsPt)
                        (symCmpXCaseClock symCmpXMMLoads.cost polyMeetCmpX))) m.size ∧
      t.heap = m.heap ∧ t.reg regLeft = .ptr u ∧ t.reg regRight = .ptr v ∧
      t.reg regOut = .scalar (encode (symCmpX x y)) := by
    cases x with
    | point p =>
      have htestL : (Comparison.equal regLeftKind regZero).target m = some true := by
        simp [Comparison.target, hmKL, hmZero, symXKind]
      cases y with
      | point q =>
        have htestR : (Comparison.equal regRightKind regZero).target m = some true := by
          simp [Comparison.target, hmKR, hmZero, symXKind]
        obtain ⟨t, htR, htH, htL, htRi, htO⟩ := symCmpXPPCase_runs hl' hr' hmLeft' hmRight' hmZero
        have hbrR := Routine.branch_runs (P := symCmpXPPCase) (Q := symCmpXPMCase) htestR htR
        have hbrL := Routine.branch_runs (c := .equal regLeftKind regZero)
          (P := Routine.branch (.equal regRightKind regZero) symCmpXPPCase symCmpXPMCase)
          (Q := Routine.branch (.equal regRightKind regZero) symCmpXMPCase symCmpXMMCase)
          htestL hbrR
        exact ⟨t, hbrL.mono (by omega) (by simp), htH, htL, htRi, htO⟩
      | meet a b c d =>
        have htestR : (Comparison.equal regRightKind regZero).target m = some false := by
          simp [Comparison.target, hmKR, hmZero, symXKind]
        obtain ⟨t, htR, htH, htL, htRi, htO⟩ := symCmpXPMCase_runs hl' hr' hmLeft' hmRight' hmZero
        have hbrR := Routine.branch_runs (P := symCmpXPPCase) (Q := symCmpXPMCase) htestR htR
        have hbrL := Routine.branch_runs (c := .equal regLeftKind regZero)
          (P := Routine.branch (.equal regRightKind regZero) symCmpXPPCase symCmpXPMCase)
          (Q := Routine.branch (.equal regRightKind regZero) symCmpXMPCase symCmpXMMCase)
          htestL hbrR
        exact ⟨t, hbrL.mono (by omega) (by simp), htH, htL, htRi, htO⟩
    | meet a b c d =>
      have htestL : (Comparison.equal regLeftKind regZero).target m = some false := by
        simp [Comparison.target, hmKL, hmZero, symXKind]
      cases y with
      | point q =>
        have htestR : (Comparison.equal regRightKind regZero).target m = some true := by
          simp [Comparison.target, hmKR, hmZero, symXKind]
        obtain ⟨t, htR, htH, htL, htRi, htO⟩ := symCmpXMPCase_runs hl' hr' hmLeft' hmRight' hmZero
        have hbrR := Routine.branch_runs (P := symCmpXMPCase) (Q := symCmpXMMCase) htestR htR
        have hbrL := Routine.branch_runs (c := .equal regLeftKind regZero)
          (P := Routine.branch (.equal regRightKind regZero) symCmpXPPCase symCmpXPMCase)
          (Q := Routine.branch (.equal regRightKind regZero) symCmpXMPCase symCmpXMMCase)
          htestL hbrR
        exact ⟨t, hbrL.mono (by omega) (by simp), htH, htL, htRi, htO⟩
      | meet e f g h_ =>
        have htestR : (Comparison.equal regRightKind regZero).target m = some false := by
          simp [Comparison.target, hmKR, hmZero, symXKind]
        obtain ⟨t, htR, htH, htL, htRi, htO⟩ := symCmpXMMCase_runs hl' hr' hmLeft' hmRight' hmZero
        have hbrR := Routine.branch_runs (P := symCmpXMPCase) (Q := symCmpXMMCase) htestR htR
        have hbrL := Routine.branch_runs (c := .equal regLeftKind regZero)
          (P := Routine.branch (.equal regRightKind regZero) symCmpXPPCase symCmpXPMCase)
          (Q := Routine.branch (.equal regRightKind regZero) symCmpXMPCase symCmpXMMCase)
          htestL hbrR
        exact ⟨t, hbrL.mono (by omega) (by simp), htH, htL, htRi, htO⟩
  obtain ⟨t, htR, htH, htL, htRi, htO⟩ := hdisp
  have hseq := Routine.seq_runs regOut hpre.1 htR
  rw [hmSize] at hseq
  refine ⟨t, ?_, htH.trans hmHeap, htL, htRi, htO⟩
  exact hseq.mono (by unfold symCmpXClock; omega) (by omega)




/-- Boolean order predicates keep the scans entirely symbolic. -/
def symLeX (a b : SymX) : Bool := symCmpX a b != .gt

def symLtX (a b : SymX) : Bool := symCmpX a b == .lt

theorem symLeX_agrees (U : Finset Point) :
    ∀ᶠ t in levels, ∀ x y : SymX,
      (∀ p ∈ (match x with | .point p => [p] | .meet a b c d => [a, b, c, d]), p ∈ activePool U) →
      (∀ p ∈ (match y with | .point p => [p] | .meet a b c d => [a, b, c, d]), p ∈ activePool U) →
      SymX.denominatorsNeZero t x → SymX.denominatorsNeZero t y →
      symLeX x y = decide (SymX.evalX t x ≤ SymX.evalX t y) := by
  filter_upwards [symCmpX_agrees U] with t h
  intro x y hx hy hdx hdy
  have hs := h x y hx hy hdx hdy
  cases hc : symCmpX x y with
  | lt =>
      have hlt : SymX.evalX t x < SymX.evalX t y := by
        simpa [hc, HasSign] using hs
      have hd : decide (SymX.evalX t x ≤ SymX.evalX t y) = true := decide_eq_true hlt.le
      simp [symLeX, hc, hd]
  | eq =>
      have heq : SymX.evalX t x = SymX.evalX t y :=
        sub_eq_zero.mp (by simpa [hc, HasSign] using hs)
      have hd : decide (SymX.evalX t x ≤ SymX.evalX t y) = true := decide_eq_true heq.le
      simp [symLeX, hc, hd]
  | gt =>
      have hgt : SymX.evalX t y < SymX.evalX t x := by
        simpa [hc, HasSign] using hs
      have hd : decide (SymX.evalX t x ≤ SymX.evalX t y) = false :=
        decide_eq_false (not_le_of_gt hgt)
      simp [symLeX, hc, hd]

theorem symLtX_agrees (U : Finset Point) :
    ∀ᶠ t in levels, ∀ x y : SymX,
      (∀ p ∈ (match x with | .point p => [p] | .meet a b c d => [a, b, c, d]), p ∈ activePool U) →
      (∀ p ∈ (match y with | .point p => [p] | .meet a b c d => [a, b, c, d]), p ∈ activePool U) →
      SymX.denominatorsNeZero t x → SymX.denominatorsNeZero t y →
      symLtX x y = decide (SymX.evalX t x < SymX.evalX t y) := by
  filter_upwards [symCmpX_agrees U] with t h
  intro x y hx hy hdx hdy
  have hs := h x y hx hy hdx hdy
  cases hc : symCmpX x y with
  | lt =>
      have hlt : SymX.evalX t x < SymX.evalX t y := by
        simpa [hc, HasSign] using hs
      have hd : decide (SymX.evalX t x < SymX.evalX t y) = true := decide_eq_true hlt
      simp [symLtX, hc, hd]
  | eq =>
      have heq : SymX.evalX t x = SymX.evalX t y :=
        sub_eq_zero.mp (by simpa [hc, HasSign] using hs)
      have hd : decide (SymX.evalX t x < SymX.evalX t y) = false :=
        decide_eq_false (not_lt_of_ge heq.symm.le)
      simp [symLtX, hc, hd]
  | gt =>
      have hgt : SymX.evalX t y < SymX.evalX t x := by
        simpa [hc, HasSign] using hs
      have hd : decide (SymX.evalX t x < SymX.evalX t y) = false :=
        decide_eq_false (not_lt_of_ge hgt.le)
      simp [symLtX, hc, hd]

/-- Source points used by a symbolic x-coordinate. -/
def SymX.points : SymX → List TaggedPoint
  | .point p => [p]
  | .meet a b c d => [a, b, c, d]

/-- A symbolic marker gap records its two endpoint coordinates. -/
structure SymGap where
  lo : SymX
  hi : SymX

def SymGap.eval (g : SymGap) (t : Params) : ℝ × ℝ :=
  (g.lo.evalX t, g.hi.evalX t)

def SymGap.points (g : SymGap) : List TaggedPoint :=
  g.lo.points ++ g.hi.points

def SymGap.denominatorsNeZero (g : SymGap) (t : Params) : Prop :=
  g.lo.denominatorsNeZero t ∧ g.hi.denominatorsNeZero t

structure SymShortcut where
  left : TaggedPoint
  right : TaggedPoint
  deriving DecidableEq

def SymShortcut.points (s : SymShortcut) : List TaggedPoint := [s.left, s.right]

def SymShortcut.evalOption (s : SymShortcut) (t : Params) : Option Shortcut :=
  if h : (s.left.eval t).1 < (s.right.eval t).1 then
    some ⟨s.left.eval t, s.right.eval t, h⟩ else none

def SymShortcut.toShortcut (s : SymShortcut) (t : Params)
    (h : (s.left.eval t).1 < (s.right.eval t).1) : Shortcut :=
  ⟨s.left.eval t, s.right.eval t, h⟩

structure SymCutGuard where
  cut : SymShortcut
  lo : SymX
  hi : SymX

def SymCutGuard.points (g : SymCutGuard) : List TaggedPoint :=
  g.cut.points ++ g.lo.points ++ g.hi.points

def SymCutGuard.denominatorsNeZero (g : SymCutGuard) (t : Params) : Prop :=
  g.lo.denominatorsNeZero t ∧ g.hi.denominatorsNeZero t

def SymCutGuard.Matches (g : SymCutGuard) (t : Params) (cg : Overlay.CutGuard) : Prop :=
  match cg with
  | ⟨cut, lo, hi, _⟩ =>
    cut.left = g.cut.left.eval t ∧ cut.right = g.cut.right.eval t ∧
      lo = g.lo.evalX t ∧ hi = g.hi.evalX t

def symGuardScan : List SymCutGuard → List TaggedPoint → List SymCutGuard × List TaggedPoint
  | [], P => ([], P)
  | g :: G, P =>
    let pre := MarkerGap.readWhile (fun p => symLtX (.point p) g.lo) P
    let mid := MarkerGap.readWhile (fun p => symLeX (.point p) g.hi) pre.rest
    let next := symGuardScan G mid.rest
    (if mid.taken.isEmpty then next.1 else g :: next.1, pre.taken ++ next.2)

def symCutRun : List TaggedPoint → Option SymShortcut
  | a :: _ :: c :: rest =>
    let z := (c :: rest).getLast (by simp)
    if symLtX (.point a) (.point z) then some ⟨a, z⟩ else none
  | _ => none

def symGapScan : List SymGap → List TaggedPoint → List SymShortcut
  | [], _ => []
  | g :: G, V =>
    let pre := MarkerGap.readWhile (fun p => symLeX (.point p) g.lo) V
    let run := MarkerGap.readWhile (fun p => symLtX (.point p) g.hi) pre.rest
    (symCutRun run.taken).toList ++ symGapScan G run.rest

def symCreate (G : List SymCutGuard) (markers vertices : List TaggedPoint)
    (gaps : List SymGap) : List SymCutGuard × List SymShortcut :=
  let linked := symGuardScan G markers
  let uncovered := symGuardScan linked.1 vertices
  let fresh := symGapScan gaps uncovered.2
  (linked.1, fresh)

theorem readWhile_map_eq (f : TaggedPoint → Bool) (g : Point → Bool)
    (P : List TaggedPoint) (t : Params)
    (h : ∀ p ∈ P, f p = g (p.eval t)) :
    (MarkerGap.readWhile f P).taken.map (·.eval t) =
        (MarkerGap.readWhile g (P.map (·.eval t))).taken ∧
      (MarkerGap.readWhile f P).rest.map (·.eval t) =
        (MarkerGap.readWhile g (P.map (·.eval t))).rest := by
  induction P with
  | nil => simp [MarkerGap.readWhile]
  | cons p P ih =>
    have hp := h p (by simp)
    have htail : ∀ q ∈ P, f q = g (q.eval t) := by
      intro q hq
      exact h q (by simp [hq])
    have tail := ih htail
    cases hv : g (p.eval t) <;> simp [MarkerGap.readWhile, hp, hv, tail]

private theorem readWhile_taken_subset (f : α → Bool) (xs : List α) :
    (MarkerGap.readWhile f xs).taken ⊆ xs := by
  induction xs with
  | nil => simp [MarkerGap.readWhile]
  | cons x xs ih =>
    cases h : f x <;> simp [MarkerGap.readWhile, h, ih]

private theorem readWhile_rest_subset (f : α → Bool) (xs : List α) :
    (MarkerGap.readWhile f xs).rest ⊆ xs := by
  induction xs with
  | nil => simp [MarkerGap.readWhile]
  | cons x xs ih =>
    cases h : f x <;> simp [MarkerGap.readWhile, h, ih]

private theorem symCutRun_agrees_at (U : Finset Point) (t : Params)
    (hlt : ∀ x y : SymX,
      (∀ p ∈ (match x with | .point p => [p] | .meet a b c d => [a, b, c, d]), p ∈ activePool U) →
      (∀ p ∈ (match y with | .point p => [p] | .meet a b c d => [a, b, c, d]), p ∈ activePool U) →
      SymX.denominatorsNeZero t x → SymX.denominatorsNeZero t y →
      symLtX x y = decide (SymX.evalX t x < SymX.evalX t y))
    {L : List TaggedPoint} (hL : ∀ p ∈ L, p ∈ activePool U) :
    List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
      sc.left = s.left.eval t ∧ sc.right = s.right.eval t)
      (symCutRun L).toList (MarkerGap.cutRun (L.map (·.eval t))).toList := by
  cases L with
  | nil => simp [symCutRun, MarkerGap.cutRun]
  | cons a L =>
    cases L with
    | nil => simp [symCutRun, MarkerGap.cutRun]
    | cons b L =>
      cases L with
      | nil => simp [symCutRun, MarkerGap.cutRun]
      | cons c rest =>
        let z := (c :: rest).getLast (by simp)
        have hleft : a ∈ activePool U := hL a (by simp)
        have hright : z ∈ activePool U := hL z (by simp [z])
        have horder := hlt (.point a) (.point z) (by simp [hleft])
          (by simp [hright]) (by simp [SymX.denominatorsNeZero])
          (by simp [SymX.denominatorsNeZero])
        have ha : SymX.evalX t (.point a) = (a.eval t).1 := rfl
        have hz' : SymX.evalX t (.point z) = (z.eval t).1 := rfl
        rw [ha, hz'] at horder
        have hlast : ((c :: rest).map (·.eval t)).getLast (by simp) = z.eval t := by
          rw [List.getLast_map]
        simp only [List.map_cons] at hlast
        simp only [symCutRun, List.map_cons, MarkerGap.cutRun]
        rw [hlast]
        change List.Forall₂ _ _ _
        by_cases hcond : (a.eval t).1 < (z.eval t).1 <;>
          simp [hcond, horder, z]

theorem symCutRun_agrees (U : Finset Point) (L : List TaggedPoint)
    (hL : ∀ p ∈ L, p ∈ activePool U) :
    ∀ᶠ t in levels,
      List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
        sc.left = s.left.eval t ∧ sc.right = s.right.eval t)
        (symCutRun L).toList (MarkerGap.cutRun (L.map (·.eval t))).toList := by
  filter_upwards [symLtX_agrees U] with t hlt
  exact symCutRun_agrees_at U t hlt hL

theorem symGuardScan_hit_subset (G : List SymCutGuard) (P : List TaggedPoint) :
    (symGuardScan G P).1 ⊆ G := by
  induction G generalizing P with
  | nil => simp [symGuardScan]
  | cons g G ih =>
    simp only [symGuardScan]
    split
    · intro x hx
      exact List.mem_cons_of_mem g (ih _ hx)
    · intro x hx
      simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (ih _ hx)

theorem symGuardScan_free_subset (G : List SymCutGuard) (P : List TaggedPoint) :
    (symGuardScan G P).2 ⊆ P := by
  induction G generalizing P with
  | nil => simp [symGuardScan]
  | cons g G ih =>
    simp only [symGuardScan]
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact readWhile_taken_subset _ _ hx
    · have hmid : x ∈
          (MarkerGap.readWhile (fun p => symLeX (.point p) g.hi)
            (MarkerGap.readWhile (fun p => symLtX (.point p) g.lo) P).rest).rest :=
        ih _ hx
      have hpre : x ∈
          (MarkerGap.readWhile (fun p => symLtX (.point p) g.lo) P).rest :=
        readWhile_rest_subset _ _ hmid
      exact readWhile_rest_subset _ _ hpre

/-! ### Part A: Algebraic agreement of symbolic scans and `symCreate` -/

theorem symGuardScan_agrees_at (U : Finset Point) (t : Params)
    (hlt : ∀ x y : SymX,
      (∀ p ∈ x.points, p ∈ activePool U) →
      (∀ p ∈ y.points, p ∈ activePool U) →
      SymX.denominatorsNeZero t x → SymX.denominatorsNeZero t y →
      symLtX x y = decide (SymX.evalX t x < SymX.evalX t y))
    (hle : ∀ x y : SymX,
      (∀ p ∈ x.points, p ∈ activePool U) →
      (∀ p ∈ y.points, p ∈ activePool U) →
      SymX.denominatorsNeZero t x → SymX.denominatorsNeZero t y →
      symLeX x y = decide (SymX.evalX t x ≤ SymX.evalX t y))
    {G : List SymCutGuard} {P : List TaggedPoint} {G_eval : List Overlay.CutGuard}
    (hG : ∀ g ∈ G, ∀ p ∈ g.points, p ∈ activePool U)
    (hP : ∀ p ∈ P, p ∈ activePool U)
    (hden : ∀ g ∈ G, g.denominatorsNeZero t)
    (hmatch : List.Forall₂ (fun g cg => g.Matches t cg) G G_eval) :
    List.Forall₂ (fun g cg => g.Matches t cg)
      (symGuardScan G P).1 (ShortcutGuardScan.scan G_eval (P.map (·.eval t))).hit ∧
    (symGuardScan G P).2.map (·.eval t) =
      (ShortcutGuardScan.scan G_eval (P.map (·.eval t))).free := by
  induction hmatch generalizing P with
  | nil =>
      simp [symGuardScan, ShortcutGuardScan.scan]
  | @cons g cg G G_eval hm hrest ih =>
      rcases cg with ⟨cut, lo, hi, hwidth⟩
      rcases hm with ⟨hcutL, hcutR, hlo, hhi⟩
      have hgm : g.Matches t ⟨cut, lo, hi, hwidth⟩ := ⟨hcutL, hcutR, hlo, hhi⟩
      have hgPts : ∀ p ∈ g.points, p ∈ activePool U := hG g List.mem_cons_self
      have hgLoPts : ∀ p ∈ g.lo.points, p ∈ activePool U := fun p hp =>
        hgPts p (by simp [SymCutGuard.points, hp])
      have hgHiPts : ∀ p ∈ g.hi.points, p ∈ activePool U := fun p hp =>
        hgPts p (by simp [SymCutGuard.points, hp])
      have hgDen : g.denominatorsNeZero t := hden g List.mem_cons_self
      let pre := MarkerGap.readWhile (fun p => symLtX (.point p) g.lo) P
      let preE := MarkerGap.readWhile (fun p : Point => decide (p.1 < lo)) (P.map (·.eval t))
      have hpreEq : pre.taken.map (·.eval t) = preE.taken ∧ pre.rest.map (·.eval t) = preE.rest := by
        apply readWhile_map_eq
        intro p hp
        have hltp := hlt (.point p) g.lo
          (fun q hq => by simp [SymX.points] at hq; rw [hq]; exact hP p hp)
          hgLoPts trivial hgDen.1
        rw [SymX.evalX, ← hlo] at hltp
        exact hltp.trans (by congr 1)
      have hpreRestPts : ∀ p ∈ pre.rest, p ∈ activePool U := fun p hp =>
        hP p (readWhile_rest_subset _ _ hp)
      let mid := MarkerGap.readWhile (fun p => symLeX (.point p) g.hi) pre.rest
      let midE := MarkerGap.readWhile (fun p : Point => decide (p.1 ≤ hi)) preE.rest
      have hmidEq : mid.taken.map (·.eval t) = midE.taken ∧ mid.rest.map (·.eval t) = midE.rest := by
        have h1 := readWhile_map_eq (fun p => symLeX (.point p) g.hi)
          (fun p : Point => decide (p.1 ≤ hi)) pre.rest t (by
            intro p hp
            have hlep := hle (.point p) g.hi
              (fun q hq => by simp [SymX.points] at hq; rw [hq]; exact hpreRestPts p hp)
              hgHiPts trivial hgDen.2
            rw [SymX.evalX, ← hhi] at hlep
            exact hlep.trans (by congr 1))
        simpa [mid, midE, hpreEq.2] using h1
      have hmidRestPts : ∀ p ∈ mid.rest, p ∈ activePool U := fun p hp =>
        hpreRestPts p (readWhile_rest_subset _ _ hp)
      have htail := ih
        (fun g' hg' => hG g' (List.mem_cons_of_mem _ hg'))
        hmidRestPts
        (fun g' hg' => hden g' (List.mem_cons_of_mem _ hg'))
      rw [hmidEq.2] at htail
      have hempty : mid.taken.isEmpty = midE.taken.isEmpty := by
        rw [← hmidEq.1, List.isEmpty_map]
      constructor
      · change List.Forall₂ _ (if mid.taken.isEmpty then (symGuardScan G mid.rest).1
            else g :: (symGuardScan G mid.rest).1)
          (if midE.taken.isEmpty then (ShortcutGuardScan.scan G_eval midE.rest).hit
            else ⟨cut, lo, hi, hwidth⟩ :: (ShortcutGuardScan.scan G_eval midE.rest).hit)
        rw [hempty]
        cases midE.taken.isEmpty
        · exact List.Forall₂.cons hgm htail.1
        · exact htail.1
      · change (pre.taken ++ (symGuardScan G mid.rest).2).map (·.eval t) =
          preE.taken ++ (ShortcutGuardScan.scan G_eval midE.rest).free
        rw [List.map_append, hpreEq.1, htail.2]

theorem symGuardScan_agrees (U : Finset Point) (G : List SymCutGuard) (P : List TaggedPoint)
    (hG : ∀ g ∈ G, ∀ p ∈ g.points, p ∈ activePool U)
    (hP : ∀ p ∈ P, p ∈ activePool U) :
    ∀ᶠ t in levels, ∀ (G_eval : List Overlay.CutGuard),
      (∀ g ∈ G, g.denominatorsNeZero t) →
      List.Forall₂ (fun g cg => g.Matches t cg) G G_eval →
      List.Forall₂ (fun g cg => g.Matches t cg)
        (symGuardScan G P).1 (ShortcutGuardScan.scan G_eval (P.map (·.eval t))).hit ∧
      (symGuardScan G P).2.map (·.eval t) =
        (ShortcutGuardScan.scan G_eval (P.map (·.eval t))).free := by
  filter_upwards [symLtX_agrees U, symLeX_agrees U] with t hlt hle G_eval hden hmatch
  exact symGuardScan_agrees_at U t hlt hle hG hP hden hmatch

private theorem forall₂_append_of_forall₂ {α β : Type*} {R : α → β → Prop}
    {a c : List α} {b d : List β}
    (h₁ : List.Forall₂ R a b) (h₂ : List.Forall₂ R c d) :
    List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h₁ with
  | nil => exact h₂
  | cons hm _ ih => exact List.Forall₂.cons hm ih

theorem symGapScan_agrees_at (U : Finset Point) (t : Params)
    (hlt : ∀ x y : SymX,
      (∀ p ∈ x.points, p ∈ activePool U) →
      (∀ p ∈ y.points, p ∈ activePool U) →
      SymX.denominatorsNeZero t x → SymX.denominatorsNeZero t y →
      symLtX x y = decide (SymX.evalX t x < SymX.evalX t y))
    (hle : ∀ x y : SymX,
      (∀ p ∈ x.points, p ∈ activePool U) →
      (∀ p ∈ y.points, p ∈ activePool U) →
      SymX.denominatorsNeZero t x → SymX.denominatorsNeZero t y →
      symLeX x y = decide (SymX.evalX t x ≤ SymX.evalX t y))
    {G : List SymGap} {V : List TaggedPoint}
    (hG : ∀ g ∈ G, ∀ p ∈ g.points, p ∈ activePool U)
    (hV : ∀ p ∈ V, p ∈ activePool U)
    (hden : ∀ g ∈ G, g.denominatorsNeZero t) :
    List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
      sc.left = s.left.eval t ∧ sc.right = s.right.eval t)
      (symGapScan G V) (MarkerGap.scan (G.map (·.eval t)) (V.map (·.eval t))).1 := by
  induction G generalizing V with
  | nil =>
      simp [symGapScan, MarkerGap.scan]
  | cons g G ih =>
      have hgPts : ∀ p ∈ g.points, p ∈ activePool U := hG g List.mem_cons_self
      have hgLoPts : ∀ p ∈ g.lo.points, p ∈ activePool U := fun p hp =>
        hgPts p (by simp [SymGap.points, hp])
      have hgHiPts : ∀ p ∈ g.hi.points, p ∈ activePool U := fun p hp =>
        hgPts p (by simp [SymGap.points, hp])
      have hgDen : g.denominatorsNeZero t := hden g List.mem_cons_self
      let pre := MarkerGap.readWhile (fun p => symLeX (.point p) g.lo) V
      let preE := MarkerGap.readWhile (fun p : Point => decide (p.1 ≤ g.lo.evalX t)) (V.map (·.eval t))
      have hpreEq : pre.taken.map (·.eval t) = preE.taken ∧ pre.rest.map (·.eval t) = preE.rest := by
        apply readWhile_map_eq
        intro p hp
        have hlep := hle (.point p) g.lo
          (fun q hq => by simp [SymX.points] at hq; rw [hq]; exact hV p hp)
          hgLoPts trivial hgDen.1
        rw [SymX.evalX] at hlep
        exact hlep.trans (by congr 1)
      have hpreRestPts : ∀ p ∈ pre.rest, p ∈ activePool U := fun p hp =>
        hV p (readWhile_rest_subset _ _ hp)
      let run := MarkerGap.readWhile (fun p => symLtX (.point p) g.hi) pre.rest
      let runE := MarkerGap.readWhile (fun p : Point => decide (p.1 < g.hi.evalX t)) preE.rest
      have hrunEq : run.taken.map (·.eval t) = runE.taken ∧ run.rest.map (·.eval t) = runE.rest := by
        have h1 := readWhile_map_eq (fun p => symLtX (.point p) g.hi)
          (fun p : Point => decide (p.1 < g.hi.evalX t)) pre.rest t (by
            intro p hp
            have hltp := hlt (.point p) g.hi
              (fun q hq => by simp [SymX.points] at hq; rw [hq]; exact hpreRestPts p hp)
              hgHiPts trivial hgDen.2
            rw [SymX.evalX] at hltp
            exact hltp.trans (by congr 1))
        simpa [run, runE, hpreEq.2] using h1
      have hrunTakenPts : ∀ p ∈ run.taken, p ∈ activePool U := fun p hp =>
        hpreRestPts p (readWhile_taken_subset _ _ hp)
      have hrunRestPts : ∀ p ∈ run.rest, p ∈ activePool U := fun p hp =>
        hpreRestPts p (readWhile_rest_subset _ _ hp)
      have hcut := symCutRun_agrees_at U t hlt hrunTakenPts
      rw [hrunEq.1] at hcut
      have htail := ih
        (fun g' hg' => hG g' (List.mem_cons_of_mem _ hg'))
        hrunRestPts
        (fun g' hg' => hden g' (List.mem_cons_of_mem _ hg'))
      rw [hrunEq.2] at htail
      change List.Forall₂ _ ((symCutRun run.taken).toList ++ symGapScan G run.rest)
        ((MarkerGap.cutRun runE.taken).toList ++ (MarkerGap.scan (G.map (·.eval t)) runE.rest).1)
      exact forall₂_append_of_forall₂ hcut htail

theorem symGapScan_agrees (U : Finset Point) (G : List SymGap) (V : List TaggedPoint)
    (hG : ∀ g ∈ G, ∀ p ∈ g.points, p ∈ activePool U)
    (hV : ∀ p ∈ V, p ∈ activePool U) :
    ∀ᶠ t in levels,
      (∀ g ∈ G, g.denominatorsNeZero t) →
      List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
        sc.left = s.left.eval t ∧ sc.right = s.right.eval t)
        (symGapScan G V) (MarkerGap.scan (G.map (·.eval t)) (V.map (·.eval t))).1 := by
  filter_upwards [symLtX_agrees U, symLeX_agrees U] with t hlt hle hden
  exact symGapScan_agrees_at U t hlt hle hG hV hden

theorem symCreate_agrees (U : Finset Point)
    (G : List SymCutGuard) (markers vertices : List TaggedPoint) (gaps : List SymGap)
    (hG : ∀ g ∈ G, ∀ p ∈ g.points, p ∈ activePool U)
    (hM : ∀ p ∈ markers, p ∈ activePool U)
    (hV : ∀ p ∈ vertices, p ∈ activePool U)
    (hGaps : ∀ g ∈ gaps, ∀ p ∈ g.points, p ∈ activePool U) :
    ∀ᶠ t in levels, ∀ (G_eval : List Overlay.CutGuard),
      (∀ g ∈ G, g.denominatorsNeZero t) →
      (∀ g ∈ gaps, g.denominatorsNeZero t) →
      List.Forall₂ (fun g cg => g.Matches t cg) G G_eval →
      let sym := symCreate G markers vertices gaps
      let eval := CreateShortcuts.create G_eval (markers.map (·.eval t))
        (vertices.map (·.eval t)) (gaps.map (·.eval t))
      List.Forall₂ (fun g cg => g.Matches t cg) sym.1 eval.saved ∧
      List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
        sc.left = s.left.eval t ∧ sc.right = s.right.eval t) sym.2 eval.newCuts := by
  let linked := symGuardScan G markers
  let uncovered := symGuardScan linked.1 vertices
  have hLinkedPts : ∀ g ∈ linked.1, ∀ p ∈ g.points, p ∈ activePool U := fun g hg =>
    hG g (symGuardScan_hit_subset G markers hg)
  have hUncovPts : ∀ p ∈ uncovered.2, p ∈ activePool U := fun p hp =>
    hV p (symGuardScan_free_subset linked.1 vertices hp)
  filter_upwards [symGuardScan_agrees U G markers hG hM,
    symGuardScan_agrees U linked.1 vertices hLinkedPts hV,
    symGapScan_agrees U gaps uncovered.2 hGaps hUncovPts] with t h1 h2 h3 G_eval hdenG hdenGaps hmatch
  have hpass1 := h1 G_eval hdenG hmatch
  have hLinkedDen : ∀ g ∈ linked.1, g.denominatorsNeZero t := fun g hg =>
    hdenG g (symGuardScan_hit_subset G markers hg)
  have hpass2 := h2 (ShortcutGuardScan.scan G_eval (markers.map (·.eval t))).hit hLinkedDen hpass1.1
  have hpass3 := h3 hdenGaps
  rw [hpass2.2] at hpass3
  exact ⟨hpass1.1, hpass3⟩

theorem SymShortcut.evalOption_eq_some {s : SymShortcut} {t : Params} {sc : Shortcut}
    (hl : sc.left = s.left.eval t) (hr : sc.right = s.right.eval t) :
    s.evalOption t = some sc := by
  cases sc with
  | mk l r hlt =>
      dsimp at hl hr
      subst hl; subst hr
      simp [SymShortcut.evalOption, hlt]

theorem forall₂_filterMap_evalOption {t : Params} {L₁ : List SymShortcut} {L₂ : List Shortcut}
    (h : List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
      sc.left = s.left.eval t ∧ sc.right = s.right.eval t) L₁ L₂) :
    L₁.filterMap (·.evalOption t) = L₂ := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
      simp [SymShortcut.evalOption_eq_some hm.1 hm.2, ih]

theorem forall₂_guard_filterMap_evalOption {t : Params} {G₁ : List SymCutGuard}
    {G₂ : List Overlay.CutGuard}
    (h : List.Forall₂ (fun g cg => g.Matches t cg) G₁ G₂) :
    G₁.filterMap (fun g => g.cut.evalOption t) = G₂.map Overlay.CutGuard.cut := by
  induction h with
  | nil => rfl
  | @cons g cg _ _ hm _ ih =>
      rcases cg with ⟨cut, lo, hi, hwidth⟩
      rcases hm with ⟨hL, hR, _, _⟩
      simp [SymShortcut.evalOption_eq_some hL hR, ih]

def symCreateFamily (t : Params) (res : List SymCutGuard × List SymShortcut) : Finset Shortcut :=
  (res.1.filterMap (fun g => g.cut.evalOption t)).toFinset ∪
    (res.2.filterMap (·.evalOption t)).toFinset

theorem symCreate_sound_at (t : Params)
    {G : List SymCutGuard} {markers vertices : List TaggedPoint} {gaps : List SymGap}
    {S T : Finset Point} {H : Finset Shortcut}
    (G_eval : List Overlay.CutGuard) (gaps_eval : List (MarkerGap S T H))
    (hag : List.Forall₂ (fun g cg => g.Matches t cg)
        (symCreate G markers vertices gaps).1
        (CreateShortcuts.create G_eval (markers.map (·.eval t))
          (vertices.map (·.eval t)) (gaps.map (·.eval t))).saved ∧
      List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
        sc.left = s.left.eval t ∧ sc.right = s.right.eval t)
        (symCreate G markers vertices gaps).2
        (CreateShortcuts.create G_eval (markers.map (·.eval t))
          (vertices.map (·.eval t)) (gaps.map (·.eval t))).newCuts)
    (hgapEq : gaps.map (·.eval t) = gaps_eval.map (fun m => (m.lo.1, m.hi.1)))
    (stored : CreateShortcuts.Extents T H G_eval)
    (seq : ShortcutGuardScan.Increasing (markers.map (·.eval t)))
    (sorted : (vertices.map (·.eval t)).Pairwise (fun p q => p.1 < q.1))
    (ord : gaps_eval.Pairwise (fun l r => l.hi.1 ≤ r.lo.1))
    (width : ∀ m ∈ gaps_eval, m.lo.1 ≤ m.hi.1)
    (runs : ∀ m ∈ gaps_eval,
      MarkerGap.cutRun ((vertices.map (·.eval t)).filter
        (CreateShortcuts.eligibleAt m (MarkerGap.guarded T H (markers.map (·.eval t)).toFinset))) =
      m.guardedCut (MarkerGap.guarded T H (markers.map (·.eval t)).toFinset))
    (active : ∀ s ∈ H, s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (outside : ∀ m ∈ gaps_eval, ∀ q ∈ markers.map (·.eval t), q.1 ∉ m.slab) :
    let sym := symCreate G markers vertices gaps
    let o := CreateShortcuts.create G_eval (markers.map (·.eval t))
      (vertices.map (·.eval t)) (gaps_eval.map fun m => (m.lo.1, m.hi.1))
    let E := (markers.map (·.eval t)).toFinset
    List.Forall₂ (fun g cg => g.Matches t cg) sym.1 o.saved ∧
    List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
      sc.left = s.left.eval t ∧ sc.right = s.right.eval t) sym.2 o.newCuts ∧
    symCreateFamily t sym = o.family ∧
    o.family = MarkerGap.renewed gaps_eval.toFinset E ∧
    (∀ k ∈ o.family, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
    (o.family : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) ∧
    (∀ p ∈ E, p ∈ frontier (clippedRegion (upperClosure T) H) →
      p ∈ frontier (clippedRegion (upperClosure T) o.family)) ∧
    (MarkerGap.Covers gaps_eval.toFinset E → CreateShortcuts.Four T o.family E) ∧
    CreateShortcuts.Sources o G_eval gaps_eval E := by
  rw [hgapEq] at hag
  rcases hag with ⟨hsaved, hnew⟩
  have hby := CreateShortcuts.create_by_runs G_eval (markers.map (·.eval t))
    (vertices.map (·.eval t)) gaps_eval stored seq sorted ord width
    (by
      intro m hm
      have hr := runs m hm
      convert hr using 2)
    active sep outside
  rcases hby with ⟨hfamEq, heff, hdisj, hfront, hfour, _, hsrc⟩
  have hfam : symCreateFamily t (symCreate G markers vertices gaps) =
      (CreateShortcuts.create G_eval (markers.map (·.eval t))
        (vertices.map (·.eval t)) (gaps_eval.map fun m => (m.lo.1, m.hi.1))).family := by
    ext k
    simp only [symCreateFamily, CreateShortcuts.Result.family, Finset.mem_union, List.mem_toFinset,
      forall₂_guard_filterMap_evalOption hsaved, forall₂_filterMap_evalOption hnew]
  refine ⟨hsaved, hnew, hfam, ?_, heff, hdisj, ?_, ?_, ?_⟩
  · convert hfamEq using 1
  · intro p hp hfr
    exact hfront p (by convert hp using 1) hfr
  · intro hcov
    have h4 : CreateShortcuts.Four T _ _ :=
      hfour (by convert hcov using 1)
    convert h4 using 1
  · convert hsrc using 1

theorem symCreate_sound (U : Finset Point)
    (G : List SymCutGuard) (markers vertices : List TaggedPoint) (gaps : List SymGap)
    (hG : ∀ g ∈ G, ∀ p ∈ g.points, p ∈ activePool U)
    (hM : ∀ p ∈ markers, p ∈ activePool U)
    (hV : ∀ p ∈ vertices, p ∈ activePool U)
    (hGaps : ∀ g ∈ gaps, ∀ p ∈ g.points, p ∈ activePool U) :
    ∀ᶠ t in levels,
      ∀ {S T : Finset Point} {H : Finset Shortcut}
        (G_eval : List Overlay.CutGuard) (gaps_eval : List (MarkerGap S T H)),
      (∀ g ∈ G, g.denominatorsNeZero t) →
      (∀ g ∈ gaps, g.denominatorsNeZero t) →
      List.Forall₂ (fun g cg => g.Matches t cg) G G_eval →
      gaps.map (·.eval t) = gaps_eval.map (fun m => (m.lo.1, m.hi.1)) →
      CreateShortcuts.Extents T H G_eval →
      ShortcutGuardScan.Increasing (markers.map (·.eval t)) →
      (vertices.map (·.eval t)).Pairwise (fun p q => p.1 < q.1) →
      gaps_eval.Pairwise (fun l r => l.hi.1 ≤ r.lo.1) →
      (∀ m ∈ gaps_eval, m.lo.1 ≤ m.hi.1) →
      (∀ m ∈ gaps_eval,
        MarkerGap.cutRun ((vertices.map (·.eval t)).filter
          (CreateShortcuts.eligibleAt m (MarkerGap.guarded T H (markers.map (·.eval t)).toFinset))) =
        m.guardedCut (MarkerGap.guarded T H (markers.map (·.eval t)).toFinset)) →
      (∀ s ∈ H, s.effective T ∧ s.Local (upperClosure S) (upperClosure T)) →
      (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) →
      (∀ m ∈ gaps_eval, ∀ q ∈ markers.map (·.eval t), q.1 ∉ m.slab) →
      let sym := symCreate G markers vertices gaps
      let o := CreateShortcuts.create G_eval (markers.map (·.eval t))
        (vertices.map (·.eval t)) (gaps_eval.map fun m => (m.lo.1, m.hi.1))
      let E := (markers.map (·.eval t)).toFinset
      List.Forall₂ (fun g cg => g.Matches t cg) sym.1 o.saved ∧
      List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
        sc.left = s.left.eval t ∧ sc.right = s.right.eval t) sym.2 o.newCuts ∧
      symCreateFamily t sym = o.family ∧
      o.family = MarkerGap.renewed gaps_eval.toFinset E ∧
      (∀ k ∈ o.family, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
      (o.family : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) ∧
      (∀ p ∈ E, p ∈ frontier (clippedRegion (upperClosure T) H) →
        p ∈ frontier (clippedRegion (upperClosure T) o.family)) ∧
      (MarkerGap.Covers gaps_eval.toFinset E → CreateShortcuts.Four T o.family E) ∧
      CreateShortcuts.Sources o G_eval gaps_eval E :=
  (symCreate_agrees U G markers vertices gaps hG hM hV hGaps).mono fun t hagree
    _ _ _ G_eval gaps_eval hdenG hdenGaps hmatch hgapEq stored seq sorted ord width runs
    active sep outside =>
    symCreate_sound_at t G_eval gaps_eval (hagree G_eval hdenG hdenGaps hmatch)
      hgapEq stored seq sorted ord width runs active sep outside

/-! ### Part B: Physical 10-field list layouts, heap helpers, and banked comparator -/

def HeapSub (h₁ h₂ : HeapFrame.Rows 10) : Prop :=
  ∀ i row, h₁.lookup i = some row → h₂.lookup i = some row

private theorem HeapSub.refl (h : HeapFrame.Rows 10) : HeapSub h h :=
  fun _ _ hl => hl

private theorem HeapSub.trans {a b c : HeapFrame.Rows 10}
    (h1 : HeapSub a b) (h2 : HeapSub b c) : HeapSub a c :=
  fun i row hl => h2 i row (h1 i row hl)

private theorem heapSub_union_left (a b : HeapFrame.Rows 10) : HeapSub a (a ∪ b) := by
  intro i row hl
  rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hl)]
  exact hl

private theorem heapSub_union_right {a b : HeapFrame.Rows 10} (hd : a.Disjoint b) :
    HeapSub b (a ∪ b) := by
  intro i row hl
  rw [Finmap.lookup_union_right (fun ha => hd i ha (Finmap.mem_of_lookup_eq_some hl))]
  exact hl

private theorem heapDisj_symm {a b : HeapFrame.Rows 10} (hd : a.Disjoint b) : b.Disjoint a :=
  fun i hb ha => hd i ha hb

private theorem heapDisj_union_left {a b c : HeapFrame.Rows 10}
    (h1 : a.Disjoint c) (h2 : b.Disjoint c) : (a ∪ b).Disjoint c := by
  intro i hab hc
  rcases Finmap.mem_union.mp hab with ha | hb
  · exact h1 i ha hc
  · exact h2 i hb hc

private theorem heapDisj_union_right {a b c : HeapFrame.Rows 10}
    (h1 : a.Disjoint b) (h2 : a.Disjoint c) : a.Disjoint (b ∪ c) :=
  heapDisj_symm (heapDisj_union_left (heapDisj_symm h1) (heapDisj_symm h2))

private theorem heap_union_card {a b : HeapFrame.Rows 10} (hd : a.Disjoint b) :
    (a ∪ b).keys.card = a.keys.card + b.keys.card := by
  rw [Finmap.keys_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun i ha hb =>
    hd i (Finmap.mem_keys.mp ha) (Finmap.mem_keys.mp hb)

private theorem heap_insert_union_left (a b : HeapFrame.Rows 10) (k : ℕ) (v : Fin 10 → Word) :
    (a ∪ b).insert k v = a.insert k v ∪ b := by
  apply Finmap.ext_lookup
  intro i
  by_cases hi : i = k
  · subst hi
    rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)),
      Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ hi]
    by_cases ha : i ∈ a
    · rw [Finmap.lookup_union_left ha,
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr ha)),
        Finmap.lookup_insert_of_ne _ hi]
    · have hna : i ∉ a.insert k v := by
        intro h
        rcases Finmap.mem_insert.mp h with rfl | h'
        · exact hi rfl
        · exact ha h'
      rw [Finmap.lookup_union_right ha, Finmap.lookup_union_right hna]

private theorem heap_insert_union_right {a b : HeapFrame.Rows 10} {k : ℕ} (hk : k ∉ a)
    (v : Fin 10 → Word) :
    (a ∪ b).insert k v = a ∪ b.insert k v := by
  apply Finmap.ext_lookup
  intro i
  by_cases hi : i = k
  · subst hi
    rw [Finmap.lookup_insert, Finmap.lookup_union_right hk, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ hi]
    by_cases ha : i ∈ a
    · rw [Finmap.lookup_union_left ha, Finmap.lookup_union_left ha]
    · rw [Finmap.lookup_union_right ha, Finmap.lookup_union_right ha,
        Finmap.lookup_insert_of_ne _ hi]

private theorem heap_insert_disjoint {a b : HeapFrame.Rows 10} {k : ℕ}
    (hd : a.Disjoint b) (hk : k ∉ b) (v : Fin 10 → Word) :
    (a.insert k v).Disjoint b := by
  intro i hi hb
  rcases Finmap.mem_insert.mp hi with rfl | ha
  · exact hk hb
  · exact hd i ha hb

private theorem heap_union_comm {a b : HeapFrame.Rows 10} (hd : a.Disjoint b) :
    a ∪ b = b ∪ a := by
  apply Finmap.ext_lookup
  intro i
  by_cases ha : i ∈ a
  · have hnb : i ∉ b := fun hb => hd i ha hb
    rw [Finmap.lookup_union_left ha, Finmap.lookup_union_right hnb]
  · by_cases hb : i ∈ b
    · rw [Finmap.lookup_union_right ha, Finmap.lookup_union_left hb]
    · rw [Finmap.lookup_union_right ha, Finmap.lookup_union_right hb,
        Finmap.lookup_eq_none.mpr ha, Finmap.lookup_eq_none.mpr hb]

private theorem heap_union_assoc (a b c : HeapFrame.Rows 10) :
    (a ∪ b) ∪ c = a ∪ (b ∪ c) := by
  apply Finmap.ext_lookup
  intro i
  by_cases ha : i ∈ a
  · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl ha)),
      Finmap.lookup_union_left ha, Finmap.lookup_union_left ha]
  · by_cases hb : i ∈ b
    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hb)),
        Finmap.lookup_union_right ha, Finmap.lookup_union_right ha,
        Finmap.lookup_union_left hb]
    · have hnab : i ∉ a ∪ b := fun h => (Finmap.mem_union.mp h).elim ha hb
      rw [Finmap.lookup_union_right hnab, Finmap.lookup_union_right ha,
        Finmap.lookup_union_right hb]

private theorem heap_keys_insert (a : HeapFrame.Rows 10) (k : ℕ) (v : Fin 10 → Word) :
    (a.insert k v).keys = insert k a.keys := by
  ext i
  simp [Finmap.mem_keys]

private theorem clearedRows_lookup (h : HeapFrame.Rows 10) (xs : List ℕ) (i : ℕ) :
    (Arena.clearedRows h xs).lookup i = if i ∈ xs then none else h.lookup i := by
  induction xs generalizing h with
  | nil => simp [Arena.clearedRows]
  | cons a xs ih =>
      change (Arena.clearedRows (h.erase a) xs).lookup i = _
      rw [ih]
      by_cases hi : i ∈ xs
      · simp [hi]
      · by_cases ha : i = a
        · subst ha
          simp [hi]
        · simp [hi, ha, Finmap.lookup_erase_ne ha]

private theorem clearedRows_union_left {a b : HeapFrame.Rows 10} {xs : List ℕ}
    (hk : a.keys = xs.toFinset) (hd : a.Disjoint b) :
    Arena.clearedRows (a ∪ b) xs = b := by
  apply Finmap.ext_lookup
  intro i
  rw [clearedRows_lookup]
  by_cases hi : i ∈ xs
  · have hia : i ∈ a := Finmap.mem_keys.mp (by rw [hk]; exact List.mem_toFinset.mpr hi)
    have hnb : i ∉ b := fun hb => hd i hia hb
    simp [hi, Finmap.lookup_eq_none.mpr hnb]
  · have hna : i ∉ a := fun ha =>
      hi (List.mem_toFinset.mp (by rw [← hk]; exact Finmap.mem_keys.mpr ha))
    simp [hi, Finmap.lookup_union_right hna]

private theorem front_eq_nil_iff (addrs : List ℕ) :
    Arena.front addrs .nil = .nil ↔ addrs = [] := by
  cases addrs <;> simp

private theorem front_append_singleton_of_ne_nil {addrs : List ℕ} (hne : addrs ≠ []) (a : ℕ) :
    Arena.front (addrs ++ [a]) .nil = Arena.front addrs .nil := by
  cases addrs with
  | nil => exact (hne rfl).elim
  | cons b bs => rfl

private theorem back_append_singleton (addrs : List ℕ) (a : ℕ) :
    Arena.back (addrs ++ [a]) .nil = .ptr a := by
  simp [Arena.back]

private theorem TaggedPointRow.mono {h₁ h₂ : HeapFrame.Rows 10} (hs : HeapSub h₁ h₂)
    {a : ℕ} {p : TaggedPoint} (hp : TaggedPointRow h₁ a p) : TaggedPointRow h₂ a p := by
  rcases hp with ⟨row, hl, h0, h1, h2⟩
  exact ⟨row, hs _ _ hl, h0, h1, h2⟩

private theorem SymXRow.mono {h₁ h₂ : HeapFrame.Rows 10} (hs : HeapSub h₁ h₂)
    {a : ℕ} {x : SymX} (hx : SymXRow h₁ a x) : SymXRow h₂ a x := by
  cases x with
  | point p =>
      rcases hx with ⟨row, pa, hl, h0, h1, hp⟩
      exact ⟨row, pa, hs _ _ hl, h0, h1, hp.mono hs⟩
  | meet p0 p1 p2 p3 =>
      rcases hx with ⟨row, a0, a1, a2, a3, hl, h0, h1, h2, h3, h4, hp0, hp1, hp2, hp3⟩
      exact ⟨row, a0, a1, a2, a3, hs _ _ hl, h0, h1, h2, h3, h4,
        hp0.mono hs, hp1.mono hs, hp2.mono hs, hp3.mono hs⟩

/-- A physical shortcut payload row holds pointers to its left and right tagged points. -/
def SymShortcutRow (h : HeapFrame.Rows 10) (a : ℕ) (sc : SymShortcut) : Prop :=
  ∃ row la ra, h.lookup a = some row ∧
    row 0 = .ptr la ∧ row 1 = .ptr ra ∧
    TaggedPointRow h la sc.left ∧ TaggedPointRow h ra sc.right

private theorem SymShortcutRow.mono {h₁ h₂ : HeapFrame.Rows 10} (hs : HeapSub h₁ h₂)
    {a : ℕ} {sc : SymShortcut} (hsc : SymShortcutRow h₁ a sc) : SymShortcutRow h₂ a sc := by
  rcases hsc with ⟨row, la, ra, hl, h0, h1, hla, hra⟩
  exact ⟨row, la, ra, hs _ _ hl, h0, h1, hla.mono hs, hra.mono hs⟩

/-- Point-list cells stored in `cellH` with tagged-point payloads in `pBase`.
Each cell has `row 0 = .scalar 0`, so it is itself a valid `SymXRow` for `.point p`. -/
def PtCells (pBase cellH : HeapFrame.Rows 10) : List TaggedPoint → List ℕ → Prop
  | [], [] => True
  | p :: ps, a :: as_ =>
      (∃ row ptAddr, cellH.lookup a = some row ∧
        row 0 = .scalar 0 ∧ row 1 = .ptr ptAddr ∧
        row 2 = Arena.front as_ .nil ∧
        TaggedPointRow pBase ptAddr p) ∧
      PtCells pBase cellH ps as_
  | _, _ => False

def SymPtList (h : HeapFrame.Rows 10) (head : Word) (xs : List TaggedPoint)
    (addrs : List ℕ) : Prop :=
  head = Arena.front addrs .nil ∧ PtCells h h xs addrs

/-- Guard-list cells stored in `cellH` with cut/lo/hi payloads in `pBase`. -/
def GuardCells (pBase cellH : HeapFrame.Rows 10) : List SymCutGuard → List ℕ → Prop
  | [], [] => True
  | g :: gs, a :: as_ =>
      (∃ row cutAddr loAddr hiAddr, cellH.lookup a = some row ∧
        row 0 = .ptr cutAddr ∧ row 1 = .ptr loAddr ∧
        row 2 = .ptr hiAddr ∧ row 3 = Arena.front as_ .nil ∧
        SymShortcutRow pBase cutAddr g.cut ∧
        SymXRow pBase loAddr g.lo ∧
        SymXRow pBase hiAddr g.hi) ∧
      GuardCells pBase cellH gs as_
  | _, _ => False

def SymGuardList (h : HeapFrame.Rows 10) (head : Word) (gs : List SymCutGuard)
    (addrs : List ℕ) : Prop :=
  head = Arena.front addrs .nil ∧ GuardCells h h gs addrs

/-- Gap-list cells stored in `cellH` with lo/hi payloads in `pBase`. -/
def GapCells (pBase cellH : HeapFrame.Rows 10) : List SymGap → List ℕ → Prop
  | [], [] => True
  | g :: gs, a :: as_ =>
      (∃ row loAddr hiAddr, cellH.lookup a = some row ∧
        row 0 = .ptr loAddr ∧ row 1 = .ptr hiAddr ∧
        row 2 = Arena.front as_ .nil ∧
        SymXRow pBase loAddr g.lo ∧
        SymXRow pBase hiAddr g.hi) ∧
      GapCells pBase cellH gs as_
  | _, _ => False

def SymGapList (h : HeapFrame.Rows 10) (head : Word) (gaps : List SymGap)
    (addrs : List ℕ) : Prop :=
  head = Arena.front addrs .nil ∧ GapCells h h gaps addrs

/-- Output shortcut-list cells stored in `cellH` with endpoint payloads in `pBase`. -/
def ShortcutCells (pBase cellH : HeapFrame.Rows 10) : List SymShortcut → List ℕ → Prop
  | [], [] => True
  | sc :: scs, a :: as_ =>
      (∃ row lAddr rAddr, cellH.lookup a = some row ∧
        row 0 = .ptr lAddr ∧ row 1 = .ptr rAddr ∧
        row 2 = Arena.front as_ .nil ∧
        TaggedPointRow pBase lAddr sc.left ∧
        TaggedPointRow pBase rAddr sc.right) ∧
      ShortcutCells pBase cellH scs as_
  | _, _ => False

def SymShortcutList (h : HeapFrame.Rows 10) (head : Word) (scs : List SymShortcut)
    (addrs : List ℕ) : Prop :=
  head = Arena.front addrs .nil ∧ ShortcutCells h h scs addrs

private theorem PtCells.mono {p1 p2 c1 c2 : HeapFrame.Rows 10}
    (hp : HeapSub p1 p2) (hc : HeapSub c1 c2) {xs : List TaggedPoint} {addrs : List ℕ}
    (h : PtCells p1 c1 xs addrs) : PtCells p2 c2 xs addrs := by
  induction xs generalizing addrs with
  | nil => cases addrs <;> simp [PtCells] at h ⊢
  | cons x xs ih =>
      cases addrs with
      | nil => exact False.elim h
      | cons a as_ =>
          rcases h with ⟨⟨row, ptAddr, hl, h0, h1, h2, hpt⟩, htail⟩
          exact ⟨⟨row, ptAddr, hc _ _ hl, h0, h1, h2, hpt.mono hp⟩, ih htail⟩

private theorem GuardCells.mono {p1 p2 c1 c2 : HeapFrame.Rows 10}
    (hp : HeapSub p1 p2) (hc : HeapSub c1 c2) {gs : List SymCutGuard} {addrs : List ℕ}
    (h : GuardCells p1 c1 gs addrs) : GuardCells p2 c2 gs addrs := by
  induction gs generalizing addrs with
  | nil => cases addrs <;> simp [GuardCells] at h ⊢
  | cons g gs ih =>
      cases addrs with
      | nil => exact False.elim h
      | cons a as_ =>
          rcases h with ⟨⟨row, ca, la, ha, hl, h0, h1, h2, h3, hcut, hlo, hhi⟩, htail⟩
          exact ⟨⟨row, ca, la, ha, hc _ _ hl, h0, h1, h2, h3,
            hcut.mono hp, hlo.mono hp, hhi.mono hp⟩, ih htail⟩

private theorem GapCells.mono {p1 p2 c1 c2 : HeapFrame.Rows 10}
    (hp : HeapSub p1 p2) (hc : HeapSub c1 c2) {gs : List SymGap} {addrs : List ℕ}
    (h : GapCells p1 c1 gs addrs) : GapCells p2 c2 gs addrs := by
  induction gs generalizing addrs with
  | nil => cases addrs <;> simp [GapCells] at h ⊢
  | cons g gs ih =>
      cases addrs with
      | nil => exact False.elim h
      | cons a as_ =>
          rcases h with ⟨⟨row, la, ha, hl, h0, h1, h2, hlo, hhi⟩, htail⟩
          exact ⟨⟨row, la, ha, hc _ _ hl, h0, h1, h2, hlo.mono hp, hhi.mono hp⟩, ih htail⟩

private theorem ShortcutCells.mono {p1 p2 c1 c2 : HeapFrame.Rows 10}
    (hp : HeapSub p1 p2) (hc : HeapSub c1 c2) {scs : List SymShortcut} {addrs : List ℕ}
    (h : ShortcutCells p1 c1 scs addrs) : ShortcutCells p2 c2 scs addrs := by
  induction scs generalizing addrs with
  | nil => cases addrs <;> simp [ShortcutCells] at h ⊢
  | cons sc scs ih =>
      cases addrs with
      | nil => exact False.elim h
      | cons a as_ =>
          rcases h with ⟨⟨row, la, ra, hl, h0, h1, h2, hla, hra⟩, htail⟩
          exact ⟨⟨row, la, ra, hc _ _ hl, h0, h1, h2, hla.mono hp, hra.mono hp⟩, ih htail⟩

private theorem PtCells.length_eq {pB cH : HeapFrame.Rows 10} {xs : List TaggedPoint}
    {addrs : List ℕ} (h : PtCells pB cH xs addrs) : addrs.length = xs.length := by
  induction xs generalizing addrs with
  | nil => cases addrs <;> simp [PtCells] at h ⊢
  | cons _ _ ih =>
      cases addrs with
      | nil => exact False.elim h
      | cons _ _ => simp [ih h.2]

private theorem GuardCells.length_eq {pB cH : HeapFrame.Rows 10} {gs : List SymCutGuard}
    {addrs : List ℕ} (h : GuardCells pB cH gs addrs) : addrs.length = gs.length := by
  induction gs generalizing addrs with
  | nil => cases addrs <;> simp [GuardCells] at h ⊢
  | cons _ _ ih =>
      cases addrs with
      | nil => exact False.elim h
      | cons _ _ => simp [ih h.2]

private theorem ShortcutCells.length_eq {pB cH : HeapFrame.Rows 10} {scs : List SymShortcut}
    {addrs : List ℕ} (h : ShortcutCells pB cH scs addrs) : addrs.length = scs.length := by
  induction scs generalizing addrs with
  | nil => cases addrs <;> simp [ShortcutCells] at h ⊢
  | cons _ _ ih =>
      cases addrs with
      | nil => exact False.elim h
      | cons _ _ => simp [ih h.2]

private theorem PtCells.spine {pB cH h : HeapFrame.Rows 10} {xs : List TaggedPoint}
    {addrs : List ℕ} (hc : PtCells pB cH xs addrs) (hsub : HeapSub cH h) :
    Arena.SpineAt (F := 8) (2 : Fin 10) h addrs := by
  induction xs generalizing addrs with
  | nil =>
      cases addrs with
      | nil => trivial
      | cons _ _ => exact False.elim hc
  | cons _ _ ih =>
      cases addrs with
      | nil => exact False.elim hc
      | cons _ _ =>
          rcases hc with ⟨⟨row, _, hl, _, _, h2, _⟩, htail⟩
          exact ⟨⟨row, hsub _ _ hl, h2⟩, ih htail⟩

private theorem GuardCells.spine {pB cH h : HeapFrame.Rows 10} {gs : List SymCutGuard}
    {addrs : List ℕ} (hc : GuardCells pB cH gs addrs) (hsub : HeapSub cH h) :
    Arena.SpineAt (F := 8) (3 : Fin 10) h addrs := by
  induction gs generalizing addrs with
  | nil =>
      cases addrs with
      | nil => trivial
      | cons _ _ => exact False.elim hc
  | cons _ _ ih =>
      cases addrs with
      | nil => exact False.elim hc
      | cons _ _ =>
          rcases hc with ⟨⟨row, _, _, _, hl, _, _, _, h3, _, _, _⟩, htail⟩
          exact ⟨⟨row, hsub _ _ hl, h3⟩, ih htail⟩

private theorem PtCells.head_symXRow {pB cH h : HeapFrame.Rows 10}
    {p : TaggedPoint} {ps : List TaggedPoint} {a : ℕ} {as_ : List ℕ}
    (hc : PtCells pB cH (p :: ps) (a :: as_)) (hp : HeapSub pB h) (hs : HeapSub cH h) :
    SymXRow h a (.point p) := by
  rcases hc.1 with ⟨row, ptAddr, hl, h0, h1, _, hpt⟩
  exact ⟨row, ptAddr, hs _ _ hl, h0, h1, hpt.mono hp⟩

private theorem PtCells.last_row {pB own : HeapFrame.Rows 10} {xs : List TaggedPoint}
    {addrs : List ℕ} (hc : PtCells pB own xs addrs) (hne : addrs ≠ []) :
    ∃ last lastRow, Arena.back addrs .nil = .ptr last ∧ last ∈ addrs ∧
      own.lookup last = some lastRow := by
  induction addrs generalizing xs with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
      cases xs with
      | nil => exact False.elim hc
      | cons x xs =>
          cases bs with
          | nil =>
              rcases hc.1 with ⟨row, _, hl, _, _, _, _⟩
              exact ⟨b, row, rfl, List.mem_cons_self, hl⟩
          | cons c cs =>
              obtain ⟨last, lastRow, hback, hmem, hl⟩ := ih hc.2 (by simp)
              refine ⟨last, lastRow, ?_, List.mem_cons_of_mem _ hmem, hl⟩
              simpa [Arena.back, List.getLast?_cons_cons] using hback

private theorem GuardCells.last_row {pB own : HeapFrame.Rows 10} {gs : List SymCutGuard}
    {addrs : List ℕ} (hc : GuardCells pB own gs addrs) (hne : addrs ≠ []) :
    ∃ last lastRow, Arena.back addrs .nil = .ptr last ∧ last ∈ addrs ∧
      own.lookup last = some lastRow := by
  induction addrs generalizing gs with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
      cases gs with
      | nil => exact False.elim hc
      | cons g gs =>
          cases bs with
          | nil =>
              rcases hc.1 with ⟨row, _, _, _, hl, _, _, _, _, _, _, _⟩
              exact ⟨b, row, rfl, List.mem_cons_self, hl⟩
          | cons c cs =>
              obtain ⟨last, lastRow, hback, hmem, hl⟩ := ih hc.2 (by simp)
              refine ⟨last, lastRow, ?_, List.mem_cons_of_mem _ hmem, hl⟩
              simpa [Arena.back, List.getLast?_cons_cons] using hback

private theorem ShortcutCells.last_row {pB own : HeapFrame.Rows 10} {scs : List SymShortcut}
    {addrs : List ℕ} (hc : ShortcutCells pB own scs addrs) (hne : addrs ≠ []) :
    ∃ last lastRow, Arena.back addrs .nil = .ptr last ∧ last ∈ addrs ∧
      own.lookup last = some lastRow := by
  induction addrs generalizing scs with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
      cases scs with
      | nil => exact False.elim hc
      | cons sc scs =>
          cases bs with
          | nil =>
              rcases hc.1 with ⟨row, _, _, hl, _, _, _, _, _⟩
              exact ⟨b, row, rfl, List.mem_cons_self, hl⟩
          | cons c cs =>
              obtain ⟨last, lastRow, hback, hmem, hl⟩ := ih hc.2 (by simp)
              refine ⟨last, lastRow, ?_, List.mem_cons_of_mem _ hmem, hl⟩
              simpa [Arena.back, List.getLast?_cons_cons] using hback

private theorem PtCells.snoc_nil {pB own : HeapFrame.Rows 10} {a ptAddr : ℕ}
    {p : TaggedPoint} {rowNew : Fin 10 → Word}
    (hk : own.keys = ∅) (hpt : TaggedPointRow pB ptAddr p)
    (h0 : rowNew 0 = .scalar 0) (h1 : rowNew 1 = .ptr ptAddr) (h2 : rowNew 2 = .nil) :
    PtCells pB (own.insert a rowNew) [p] [a] ∧
      (own.insert a rowNew).keys = ([a] : List ℕ).toFinset ∧ ([a] : List ℕ).Nodup := by
  refine ⟨⟨⟨rowNew, ptAddr, Finmap.lookup_insert _, h0, h1, h2, hpt⟩, trivial⟩, ?_,
    List.nodup_singleton a⟩
  rw [heap_keys_insert, hk]
  simp

private theorem PtCells.snoc_cons {pB own : HeapFrame.Rows 10}
    {xs : List TaggedPoint} {addrs : List ℕ} {a ptAddr last : ℕ}
    {p : TaggedPoint} {rowNew lastRow : Fin 10 → Word}
    (hc : PtCells pB own xs addrs) (hne : addrs ≠ [])
    (hnd : addrs.Nodup) (hk : own.keys = addrs.toFinset) (hfresh : a ∉ addrs)
    (hback : Arena.back addrs .nil = .ptr last) (hlast : own.lookup last = some lastRow)
    (hpt : TaggedPointRow pB ptAddr p)
    (h0 : rowNew 0 = .scalar 0) (h1 : rowNew 1 = .ptr ptAddr) (h2 : rowNew 2 = .nil) :
    let own' := (own.insert a rowNew).insert last (Function.update lastRow 2 (.ptr a))
    PtCells pB own' (xs ++ [p]) (addrs ++ [a]) ∧
      own'.keys = (addrs ++ [a]).toFinset ∧ (addrs ++ [a]).Nodup := by
  dsimp only
  have hlastMem : last ∈ addrs := Arena.back_mem hback.symm
  have hlastNeA : last ≠ a := fun h => hfresh (h ▸ hlastMem)
  have hkeys : ((own.insert a rowNew).insert last (Function.update lastRow 2 (.ptr a))).keys =
      (addrs ++ [a]).toFinset := by
    rw [heap_keys_insert, heap_keys_insert, hk]
    ext i
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | rfl | hi)
      · exact .inl hlastMem
      · exact .inr rfl
      · exact .inl hi
    · rintro (hi | rfl)
      · exact .inr (.inr hi)
      · exact .inr (.inl rfl)
  have hnd' : (addrs ++ [a]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton a, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    exact hfresh hx
  suffices hchain : ∀ (ys : List TaggedPoint) (bs : List ℕ),
      PtCells pB own ys bs → bs ≠ [] → bs.Nodup → a ∉ bs →
      Arena.back bs .nil = .ptr last →
      PtCells pB ((own.insert a rowNew).insert last (Function.update lastRow 2 (.ptr a)))
        (ys ++ [p]) (bs ++ [a]) from
    ⟨hchain xs addrs hc hne hnd hfresh hback, hkeys, hnd'⟩
  intro ys bs
  induction bs generalizing ys with
  | nil => intro _ hne'; exact (hne' rfl).elim
  | cons b bs ih =>
      intro hys _ hndB hfa hbck
      cases ys with
      | nil => exact False.elim hys
      | cons y ys =>
          cases bs with
          | nil =>
              cases ys with
              | cons _ _ => exact False.elim hys.2
              | nil =>
                  have hbl : b = last := Word.ptr.inj (by simpa [Arena.back] using hbck)
                  subst hbl
                  rcases hys.1 with ⟨row, ptB, hlb, hb0, hb1, _, hptB⟩
                  have hrowEq : row = lastRow := Option.some.inj (hlb.symm.trans hlast)
                  subst hrowEq
                  refine ⟨⟨Function.update row 2 (.ptr a), ptB, Finmap.lookup_insert _,
                    by simpa using hb0, by simpa using hb1, by simp, hptB⟩, ?_⟩
                  refine ⟨⟨rowNew, ptAddr, ?_, h0, h1, h2, hpt⟩, trivial⟩
                  rw [Finmap.lookup_insert_of_ne _ (Ne.symm hlastNeA), Finmap.lookup_insert]
          | cons c cs =>
              have hbck' : Arena.back (c :: cs) .nil = .ptr last := by
                simpa [Arena.back, List.getLast?_cons_cons] using hbck
              have hlastTail : last ∈ c :: cs := Arena.back_mem hbck'.symm
              have hndCons := List.nodup_cons.mp hndB
              have hbNeLast : b ≠ last := fun h => hndCons.1 (h ▸ hlastTail)
              have hbNeA : b ≠ a := fun h => hfa (h ▸ List.mem_cons_self)
              rcases hys.1 with ⟨row, ptB, hlb, hb0, hb1, hb2, hptB⟩
              refine ⟨⟨row, ptB, ?_, hb0, hb1, ?_, hptB⟩,
                ih ys hys.2 (by simp) hndCons.2 (fun h => hfa (List.mem_cons_of_mem _ h)) hbck'⟩
              · rw [Finmap.lookup_insert_of_ne _ hbNeLast,
                  Finmap.lookup_insert_of_ne _ hbNeA, hlb]
              · simpa [Arena.front] using hb2

private theorem GuardCells.snoc_nil {pB own : HeapFrame.Rows 10} {a cutAddr loAddr hiAddr : ℕ}
    {g : SymCutGuard} {rowNew : Fin 10 → Word}
    (hk : own.keys = ∅) (hcut : SymShortcutRow pB cutAddr g.cut)
    (hlo : SymXRow pB loAddr g.lo) (hhi : SymXRow pB hiAddr g.hi)
    (h0 : rowNew 0 = .ptr cutAddr) (h1 : rowNew 1 = .ptr loAddr)
    (h2 : rowNew 2 = .ptr hiAddr) (h3 : rowNew 3 = .nil) :
    GuardCells pB (own.insert a rowNew) [g] [a] ∧
      (own.insert a rowNew).keys = ([a] : List ℕ).toFinset ∧ ([a] : List ℕ).Nodup := by
  refine ⟨⟨⟨rowNew, cutAddr, loAddr, hiAddr, Finmap.lookup_insert _,
    h0, h1, h2, h3, hcut, hlo, hhi⟩, trivial⟩, ?_, List.nodup_singleton a⟩
  rw [heap_keys_insert, hk]
  simp

private theorem GuardCells.snoc_cons {pB own : HeapFrame.Rows 10}
    {gs : List SymCutGuard} {addrs : List ℕ} {a cutAddr loAddr hiAddr last : ℕ}
    {g : SymCutGuard} {rowNew lastRow : Fin 10 → Word}
    (hc : GuardCells pB own gs addrs) (hne : addrs ≠ [])
    (hnd : addrs.Nodup) (hk : own.keys = addrs.toFinset) (hfresh : a ∉ addrs)
    (hback : Arena.back addrs .nil = .ptr last) (hlast : own.lookup last = some lastRow)
    (hcut : SymShortcutRow pB cutAddr g.cut)
    (hlo : SymXRow pB loAddr g.lo) (hhi : SymXRow pB hiAddr g.hi)
    (h0 : rowNew 0 = .ptr cutAddr) (h1 : rowNew 1 = .ptr loAddr)
    (h2 : rowNew 2 = .ptr hiAddr) (h3 : rowNew 3 = .nil) :
    let own' := (own.insert a rowNew).insert last (Function.update lastRow 3 (.ptr a))
    GuardCells pB own' (gs ++ [g]) (addrs ++ [a]) ∧
      own'.keys = (addrs ++ [a]).toFinset ∧ (addrs ++ [a]).Nodup := by
  dsimp only
  have hlastMem : last ∈ addrs := Arena.back_mem hback.symm
  have hlastNeA : last ≠ a := fun h => hfresh (h ▸ hlastMem)
  have hkeys : ((own.insert a rowNew).insert last (Function.update lastRow 3 (.ptr a))).keys =
      (addrs ++ [a]).toFinset := by
    rw [heap_keys_insert, heap_keys_insert, hk]
    ext i
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | rfl | hi)
      · exact .inl hlastMem
      · exact .inr rfl
      · exact .inl hi
    · rintro (hi | rfl)
      · exact .inr (.inr hi)
      · exact .inr (.inl rfl)
  have hnd' : (addrs ++ [a]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton a, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    exact hfresh hx
  suffices hchain : ∀ (ys : List SymCutGuard) (bs : List ℕ),
      GuardCells pB own ys bs → bs ≠ [] → bs.Nodup → a ∉ bs →
      Arena.back bs .nil = .ptr last →
      GuardCells pB ((own.insert a rowNew).insert last (Function.update lastRow 3 (.ptr a)))
        (ys ++ [g]) (bs ++ [a]) from
    ⟨hchain gs addrs hc hne hnd hfresh hback, hkeys, hnd'⟩
  intro ys bs
  induction bs generalizing ys with
  | nil => intro _ hne'; exact (hne' rfl).elim
  | cons b bs ih =>
      intro hys _ hndB hfa hbck
      cases ys with
      | nil => exact False.elim hys
      | cons y ys =>
          cases bs with
          | nil =>
              cases ys with
              | cons _ _ => exact False.elim hys.2
              | nil =>
                  have hbl : b = last := Word.ptr.inj (by simpa [Arena.back] using hbck)
                  subst hbl
                  rcases hys.1 with ⟨row, cB, lB, hB, hlb, hb0, hb1, hb2, _, hcB, hlB, hhB⟩
                  have hrowEq : row = lastRow := Option.some.inj (hlb.symm.trans hlast)
                  subst hrowEq
                  refine ⟨⟨Function.update row 3 (.ptr a), cB, lB, hB, Finmap.lookup_insert _,
                    by simpa using hb0, by simpa using hb1, by simpa using hb2, by simp,
                    hcB, hlB, hhB⟩, ?_⟩
                  refine ⟨⟨rowNew, cutAddr, loAddr, hiAddr, ?_, h0, h1, h2, h3, hcut, hlo, hhi⟩,
                    trivial⟩
                  rw [Finmap.lookup_insert_of_ne _ (Ne.symm hlastNeA), Finmap.lookup_insert]
          | cons c cs =>
              have hbck' : Arena.back (c :: cs) .nil = .ptr last := by
                simpa [Arena.back, List.getLast?_cons_cons] using hbck
              have hlastTail : last ∈ c :: cs := Arena.back_mem hbck'.symm
              have hndCons := List.nodup_cons.mp hndB
              have hbNeLast : b ≠ last := fun h => hndCons.1 (h ▸ hlastTail)
              have hbNeA : b ≠ a := fun h => hfa (h ▸ List.mem_cons_self)
              rcases hys.1 with ⟨row, cB, lB, hB, hlb, hb0, hb1, hb2, hb3, hcB, hlB, hhB⟩
              refine ⟨⟨row, cB, lB, hB, ?_, hb0, hb1, hb2, ?_, hcB, hlB, hhB⟩,
                ih ys hys.2 (by simp) hndCons.2 (fun h => hfa (List.mem_cons_of_mem _ h)) hbck'⟩
              · rw [Finmap.lookup_insert_of_ne _ hbNeLast,
                  Finmap.lookup_insert_of_ne _ hbNeA, hlb]
              · simpa [Arena.front] using hb3

private theorem ShortcutCells.snoc_nil {pB own : HeapFrame.Rows 10} {a lAddr rAddr : ℕ}
    {sc : SymShortcut} {rowNew : Fin 10 → Word}
    (hk : own.keys = ∅) (hl : TaggedPointRow pB lAddr sc.left)
    (hr : TaggedPointRow pB rAddr sc.right)
    (h0 : rowNew 0 = .ptr lAddr) (h1 : rowNew 1 = .ptr rAddr) (h2 : rowNew 2 = .nil) :
    ShortcutCells pB (own.insert a rowNew) [sc] [a] ∧
      (own.insert a rowNew).keys = ([a] : List ℕ).toFinset ∧ ([a] : List ℕ).Nodup := by
  refine ⟨⟨⟨rowNew, lAddr, rAddr, Finmap.lookup_insert _, h0, h1, h2, hl, hr⟩, trivial⟩, ?_,
    List.nodup_singleton a⟩
  rw [heap_keys_insert, hk]
  simp

private theorem ShortcutCells.snoc_cons {pB own : HeapFrame.Rows 10}
    {scs : List SymShortcut} {addrs : List ℕ} {a lAddr rAddr last : ℕ}
    {sc : SymShortcut} {rowNew lastRow : Fin 10 → Word}
    (hc : ShortcutCells pB own scs addrs) (hne : addrs ≠ [])
    (hnd : addrs.Nodup) (hk : own.keys = addrs.toFinset) (hfresh : a ∉ addrs)
    (hback : Arena.back addrs .nil = .ptr last) (hlast : own.lookup last = some lastRow)
    (hl : TaggedPointRow pB lAddr sc.left) (hr : TaggedPointRow pB rAddr sc.right)
    (h0 : rowNew 0 = .ptr lAddr) (h1 : rowNew 1 = .ptr rAddr) (h2 : rowNew 2 = .nil) :
    let own' := (own.insert a rowNew).insert last (Function.update lastRow 2 (.ptr a))
    ShortcutCells pB own' (scs ++ [sc]) (addrs ++ [a]) ∧
      own'.keys = (addrs ++ [a]).toFinset ∧ (addrs ++ [a]).Nodup := by
  dsimp only
  have hlastMem : last ∈ addrs := Arena.back_mem hback.symm
  have hlastNeA : last ≠ a := fun h => hfresh (h ▸ hlastMem)
  have hkeys : ((own.insert a rowNew).insert last (Function.update lastRow 2 (.ptr a))).keys =
      (addrs ++ [a]).toFinset := by
    rw [heap_keys_insert, heap_keys_insert, hk]
    ext i
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | rfl | hi)
      · exact .inl hlastMem
      · exact .inr rfl
      · exact .inl hi
    · rintro (hi | rfl)
      · exact .inr (.inr hi)
      · exact .inr (.inl rfl)
  have hnd' : (addrs ++ [a]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton a, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    exact hfresh hx
  suffices hchain : ∀ (ys : List SymShortcut) (bs : List ℕ),
      ShortcutCells pB own ys bs → bs ≠ [] → bs.Nodup → a ∉ bs →
      Arena.back bs .nil = .ptr last →
      ShortcutCells pB ((own.insert a rowNew).insert last (Function.update lastRow 2 (.ptr a)))
        (ys ++ [sc]) (bs ++ [a]) from
    ⟨hchain scs addrs hc hne hnd hfresh hback, hkeys, hnd'⟩
  intro ys bs
  induction bs generalizing ys with
  | nil => intro _ hne'; exact (hne' rfl).elim
  | cons b bs ih =>
      intro hys _ hndB hfa hbck
      cases ys with
      | nil => exact False.elim hys
      | cons y ys =>
          cases bs with
          | nil =>
              cases ys with
              | cons _ _ => exact False.elim hys.2
              | nil =>
                  have hbl : b = last := Word.ptr.inj (by simpa [Arena.back] using hbck)
                  subst hbl
                  rcases hys.1 with ⟨row, lB, rB, hlb, hb0, hb1, _, hlB, hrB⟩
                  have hrowEq : row = lastRow := Option.some.inj (hlb.symm.trans hlast)
                  subst hrowEq
                  refine ⟨⟨Function.update row 2 (.ptr a), lB, rB, Finmap.lookup_insert _,
                    by simpa using hb0, by simpa using hb1, by simp, hlB, hrB⟩, ?_⟩
                  refine ⟨⟨rowNew, lAddr, rAddr, ?_, h0, h1, h2, hl, hr⟩, trivial⟩
                  rw [Finmap.lookup_insert_of_ne _ (Ne.symm hlastNeA), Finmap.lookup_insert]
          | cons c cs =>
              have hbck' : Arena.back (c :: cs) .nil = .ptr last := by
                simpa [Arena.back, List.getLast?_cons_cons] using hbck
              have hlastTail : last ∈ c :: cs := Arena.back_mem hbck'.symm
              have hndCons := List.nodup_cons.mp hndB
              have hbNeLast : b ≠ last := fun h => hndCons.1 (h ▸ hlastTail)
              have hbNeA : b ≠ a := fun h => hfa (h ▸ List.mem_cons_self)
              rcases hys.1 with ⟨row, lB, rB, hlb, hb0, hb1, hb2, hlB, hrB⟩
              refine ⟨⟨row, lB, rB, ?_, hb0, hb1, ?_, hlB, hrB⟩,
                ih ys hys.2 (by simp) hndCons.2 (fun h => hfa (List.mem_cons_of_mem _ h)) hbck'⟩
              · rw [Finmap.lookup_insert_of_ne _ hbNeLast,
                  Finmap.lookup_insert_of_ne _ hbNeA, hlb]
              · simpa [Arena.front] using hb2

private theorem symCmpX_bank_runs (K : ℕ) {u v : ℕ} {x y : SymX}
    (s : Store (symCmpXRegs + K) 10)
    (hl : SymXRow s.heap u x) (hr : SymXRow s.heap v y)
    (hleft : s.reg (Fin.castAdd K regLeft) = .ptr u)
    (hright : s.reg (Fin.castAdd K regRight) = .ptr v) :
    ∃ t, (symCmpXRoutine.bank K).Runs s t symCmpXClock s.size ∧
      t.heap = s.heap ∧
      t.reg (Fin.castAdd K regOut) = .scalar (encode (symCmpX x y)) ∧
      ∀ j : Fin K, t.reg (Fin.natAdd symCmpXRegs j) = s.reg (Fin.natAdd symCmpXRegs j) := by
  obtain ⟨t0, hrun0, hheap0, _, _, hout0⟩ :=
    symCmpXRoutine_runs u v x y s.base hl hr hleft hright
  have hbank := Routine.bank_runs symCmpXRoutine s.extra hrun0
  rw [Store.extend_base] at hbank
  refine ⟨t0.extend s.extra, hbank, hheap0, ?_, ?_⟩
  · simpa [Store.extend] using hout0
  · intro j
    simp [Store.extend, Store.extra]

private theorem encode_lt_zero_iff (o : Ordering) : encode o < 0 ↔ o = .lt := by
  cases o <;> norm_num [encode]

private theorem zero_lt_encode_iff (o : Ordering) : 0 < encode o ↔ o = .gt := by
  cases o <;> norm_num [encode]

theorem symGuardScan_hit_length_le (G : List SymCutGuard) (P : List TaggedPoint) :
    (symGuardScan G P).1.length ≤ G.length := by
  induction G generalizing P with
  | nil => simp [symGuardScan]
  | cons g G ih =>
      simp only [symGuardScan]
      split
      · exact (ih _).trans (Nat.le_succ _)
      · simpa using Nat.succ_le_succ (ih _)

theorem symGuardScan_free_length_le (G : List SymCutGuard) (P : List TaggedPoint) :
    (symGuardScan G P).2.length ≤ P.length := by
  induction G generalizing P with
  | nil => simp [symGuardScan]
  | cons g G ih =>
      simp only [symGuardScan, List.length_append]
      let pre := MarkerGap.readWhile (fun p => symLtX (.point p) g.lo) P
      let mid := MarkerGap.readWhile (fun p => symLeX (.point p) g.hi) pre.rest
      have h1 : pre.taken.length + pre.rest.length = P.length ∧ pre.visits = pre.taken.length + 1 :=
        MarkerGap.readWhile_cost (fun p => symLtX (.point p) g.lo) P
      have h2 : mid.taken.length + mid.rest.length = pre.rest.length ∧
          mid.visits = mid.taken.length + 1 :=
        MarkerGap.readWhile_cost (fun p => symLeX (.point p) g.hi) pre.rest
      have h3 := ih mid.rest
      change pre.taken.length + (symGuardScan G mid.rest).2.length ≤ P.length
      omega

theorem symGapScan_length_le (G : List SymGap) (V : List TaggedPoint) :
    (symGapScan G V).length ≤ G.length := by
  induction G generalizing V with
  | nil => simp [symGapScan]
  | cons g G ih =>
      let pre := MarkerGap.readWhile (fun p => symLeX (.point p) g.lo) V
      let run := MarkerGap.readWhile (fun p => symLtX (.point p) g.hi) pre.rest
      have hopt : (symCutRun run.taken).toList.length ≤ 1 := by
        cases symCutRun run.taken <;> simp
      have htail := ih run.rest
      change ((symCutRun run.taken).toList ++ symGapScan G run.rest).length ≤ G.length + 1
      rw [List.length_append]
      omega

/-! ### Part B.2: Generic Script helpers and `guardScanRoutine` (Pass 1 & Pass 2) -/

private theorem heap_insert_insert (h : HeapFrame.Rows 10) (k : ℕ) (v₁ v₂ : Fin 10 → Word) :
    (h.insert k v₁).insert k v₂ = h.insert k v₂ := by
  apply Finmap.ext_lookup
  intro i
  by_cases hi : i = k
  · subst hi; simp
  · simp [Finmap.lookup_insert_of_ne _ hi]

private theorem heap_empty_union (h : HeapFrame.Rows 10) : (∅ : HeapFrame.Rows 10) ∪ h = h := by
  apply Finmap.ext_lookup
  intro i
  simp

private theorem heap_disjoint_empty_left (h : HeapFrame.Rows 10) :
    (∅ : HeapFrame.Rows 10).Disjoint h := by
  intro i hi _
  exact Finmap.notMem_empty hi

private theorem regNatAdd_ne_of_ne {R K : ℕ} {i j : Fin K} (h : i ≠ j) :
    Fin.natAdd R i ≠ Fin.natAdd R j :=
  (Fin.natAdd_inj R).not.mpr h

private theorem regCastAdd_ne_natAdd {R K : ℕ} (r : Fin R) (i : Fin K) :
    Fin.castAdd K r ≠ Fin.natAdd R i := by
  intro heq
  have hv := congrArg Fin.val heq
  simp at hv
  omega

def scSeq {R : ℕ} : List (Script R 10) → Script R 10
  | [] => .skip
  | a :: as => .seq a (scSeq as)

def scClear {R : ℕ} (d : Fin R) : Script R 10 :=
  .atom (.assignment (.clear d))

def scConst {R : ℕ} (v : ℝ) (d : Fin R) : Script R 10 :=
  .atom (.assignment (.constant v d))

def scCopy {R : ℕ} (x d : Fin R) : Script R 10 :=
  .atom (.assignment (.copy x d))

def scAdd {R : ℕ} (x y d : Fin R) : Script R 10 :=
  .atom (.assignment (.arithmetic .add x y d))

def scRead {R : ℕ} (b : Fin R) (f : Fin 10) (d : Fin R) : Script R 10 :=
  .atom (.read b f d)

def scWrite {R : ℕ} (b : Fin R) (f : Fin 10) (v : Fin R) : Script R 10 :=
  .atom (.write b f v)

private theorem scSeq_cons_exec {R : ℕ} (a : Script R 10) (as : List (Script R 10))
    {s s1 t : Store R 10} (h1 : a.exec s = some s1) (h2 : (scSeq as).exec s1 = some t) :
    (scSeq (a :: as)).exec s = some t := by
  simp [scSeq, Script.exec, h1, h2]

private theorem scClear_exec {R : ℕ} (d : Fin R) (s : Store R 10) :
    (scClear d).exec s = some (s.put d .nil) := rfl

private theorem scConst_exec {R : ℕ} (v : ℝ) (d : Fin R) (s : Store R 10) :
    (scConst v d).exec s = some (s.put d (.scalar v)) := rfl

private theorem scCopy_exec {R : ℕ} (x d : Fin R) (s : Store R 10) :
    (scCopy x d).exec s = some (s.put d (s.reg x)) := rfl

private theorem scAdd_exec {R : ℕ} (x y d : Fin R) (s : Store R 10) {u v : ℝ}
    (hx : s.reg x = .scalar u) (hy : s.reg y = .scalar v) :
    (scAdd x y d).exec s = some (s.put d (.scalar (u + v))) := by
  simp [scAdd, Script.exec, Atom.exec, Assignment.eval, hx, hy, Arithmetic.eval]

private theorem scRead_exec {R : ℕ} (b : Fin R) (f : Fin 10) (d : Fin R) (s : Store R 10)
    {a : ℕ} {row : Fin 10 → Word} (hb : s.reg b = .ptr a) (hl : s.heap.lookup a = some row) :
    (scRead b f d).exec s = some (s.put d (row f)) := by
  simp [scRead, Script.exec, Atom.exec, hb, hl]

private theorem scWrite_exec {R : ℕ} (b : Fin R) (f : Fin 10) (v : Fin R) (s : Store R 10)
    {a : ℕ} {row : Fin 10 → Word} (hb : s.reg b = .ptr a) (hl : s.heap.lookup a = some row) :
    (scWrite b f v).exec s =
      some { s with heap := s.heap.insert a (Function.update row f (s.reg v)) } := by
  simp [scWrite, Script.exec, Atom.exec, hb, hl]

abbrev GuardRegs : ℕ := symCmpXRegs + 16

abbrev gReg (i : Fin 16) : Fin GuardRegs := Fin.natAdd symCmpXRegs i
abbrev gCmpLeft : Fin GuardRegs := Fin.castAdd 16 regLeft
abbrev gCmpRight : Fin GuardRegs := Fin.castAdd 16 regRight
abbrev gCmpOut : Fin GuardRegs := Fin.castAdd 16 regOut

abbrev gCurG : Fin GuardRegs := gReg 0
abbrev gCurP : Fin GuardRegs := gReg 1
abbrev gHitHead : Fin GuardRegs := gReg 2
abbrev gFreeHead : Fin GuardRegs := gReg 3
abbrev gHitTail : Fin GuardRegs := gReg 4
abbrev gFreeTail : Fin GuardRegs := gReg 5
abbrev gNil : Fin GuardRegs := gReg 6
abbrev gZero : Fin GuardRegs := gReg 7
abbrev gOne : Fin GuardRegs := gReg 8
abbrev gFlag : Fin GuardRegs := gReg 9
abbrev gHitFlag : Fin GuardRegs := gReg 10
abbrev gNew : Fin GuardRegs := gReg 11
abbrev gTmp0 : Fin GuardRegs := gReg 12
abbrev gTmp1 : Fin GuardRegs := gReg 13
abbrev gTmp2 : Fin GuardRegs := gReg 14
abbrev gTargetX : Fin GuardRegs := gReg 15

def appendPtScript : Script GuardRegs 10 :=
  scSeq [
    scWrite gNew 0 gZero,
    scRead gCurP 1 gTmp0,
    scWrite gNew 1 gTmp0,
    scWrite gNew 2 gNil,
    .branch (.equal gFreeHead gNil)
      (scSeq [scCopy gNew gFreeHead, scCopy gNew gFreeTail])
      (scSeq [scWrite gFreeTail 2 gNew, scCopy gNew gFreeTail])
  ]

def appendPtCell : Routine GuardRegs 10 :=
  Routine.seq gNil (DCH.Unified.Barrier.allocReg gNew) (appendPtScript.code gNil)

def appendGuardScript : Script GuardRegs 10 :=
  scSeq [
    scRead gCurG 0 gTmp0,
    scRead gCurG 1 gTmp1,
    scRead gCurG 2 gTmp2,
    scWrite gNew 0 gTmp0,
    scWrite gNew 1 gTmp1,
    scWrite gNew 2 gTmp2,
    scWrite gNew 3 gNil,
    .branch (.equal gHitHead gNil)
      (scSeq [scCopy gNew gHitHead, scCopy gNew gHitTail])
      (scSeq [scWrite gHitTail 3 gNew, scCopy gNew gHitTail])
  ]

def appendGuardCell : Routine GuardRegs 10 :=
  Routine.seq gNil (DCH.Unified.Barrier.allocReg gNew) (appendGuardScript.code gNil)

def guardPreStep : Routine GuardRegs 10 :=
  Routine.branch (.equal gCurP gNil)
    ((scCopy gZero gFlag).code gNil)
    (Routine.seq gNil ((scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).code gNil)
      (Routine.seq gNil (symCmpXRoutine.bank 16)
        (Routine.branch (.less gCmpOut gZero)
          (Routine.seq gNil appendPtCell ((scRead gCurP 2 gCurP).code gNil))
          ((scCopy gZero gFlag).code gNil))))

def guardPreLoop : Routine GuardRegs 10 :=
  Routine.seq gNil ((scCopy gOne gFlag).code gNil)
    (Routine.repeatWhile (.equal gFlag gOne) gNil guardPreStep)

def guardMidStep : Routine GuardRegs 10 :=
  Routine.branch (.equal gCurP gNil)
    ((scCopy gZero gFlag).code gNil)
    (Routine.seq gNil ((scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).code gNil)
      (Routine.seq gNil (symCmpXRoutine.bank 16)
        (Routine.branch (.less gZero gCmpOut)
          ((scCopy gZero gFlag).code gNil)
          ((scSeq [scCopy gOne gHitFlag, scRead gCurP 2 gCurP]).code gNil))))

def guardMidLoop : Routine GuardRegs 10 :=
  Routine.seq gNil ((scSeq [scCopy gZero gHitFlag, scCopy gOne gFlag]).code gNil)
    (Routine.repeatWhile (.equal gFlag gOne) gNil guardMidStep)

def guardOuterStep : Routine GuardRegs 10 :=
  Routine.branch (.equal gCurG gNil)
    ((scCopy gZero gFlag).code gNil)
    (Routine.seq gNil ((scRead gCurG 1 gTargetX).code gNil)
      (Routine.seq gNil guardPreLoop
        (Routine.seq gNil ((scRead gCurG 2 gTargetX).code gNil)
          (Routine.seq gNil guardMidLoop
            (Routine.seq gNil
              (Routine.branch (.equal gHitFlag gOne) appendGuardCell (Routine.skip GuardRegs 10))
              ((scSeq [scRead gCurG 3 gCurG, scCopy gOne gFlag]).code gNil))))))

def guardTailStep : Routine GuardRegs 10 :=
  Routine.branch (.equal gCurP gNil)
    ((scCopy gZero gFlag).code gNil)
    (Routine.seq gNil appendPtCell ((scRead gCurP 2 gCurP).code gNil))

def guardTailLoop : Routine GuardRegs 10 :=
  Routine.seq gNil ((scCopy gOne gFlag).code gNil)
    (Routine.repeatWhile (.equal gFlag gOne) gNil guardTailStep)

def guardInitScript : Script GuardRegs 10 :=
  scSeq [
    scClear gNil,
    scConst 0 gZero,
    scConst 1 gOne,
    scClear gHitHead,
    scClear gHitTail,
    scClear gFreeHead,
    scClear gFreeTail,
    scCopy gOne gFlag
  ]

/-- Physical Pass 1 / Pass 2 guard-and-point lockstep scan routine over `symCmpXRoutine`. -/
def guardScanRoutine : Routine GuardRegs 10 :=
  Routine.seq gNil (guardInitScript.code gNil)
    (Routine.seq gNil (Routine.repeatWhile (.equal gFlag gOne) gNil guardOuterStep)
      guardTailLoop)

def guardStepClock : ℕ :=
  symCmpXClock + appendPtScript.cost + appendGuardScript.cost + 40

def guardScanUnitClock : ℕ :=
  6 * guardStepClock + 60

private structure GuardInv (pBase frame hitRows freeRows : HeapFrame.Rows 10)
    (hits : List SymCutGuard) (hitAddrs : List ℕ)
    (frees : List TaggedPoint) (freeAddrs : List ℕ)
    (remG : List SymCutGuard) (remGAddrs : List ℕ)
    (remP : List TaggedPoint) (remPAddrs : List ℕ)
    (s : Store GuardRegs 10) : Prop where
  heap : s.heap = hitRows ∪ freeRows ∪ frame
  disjHF : hitRows.Disjoint freeRows
  disjHFr : hitRows.Disjoint frame
  disjFFr : freeRows.Disjoint frame
  pBaseSub : HeapSub pBase frame
  hitCells : GuardCells pBase hitRows hits hitAddrs
  hitKeys : hitRows.keys = hitAddrs.toFinset
  hitNodup : hitAddrs.Nodup
  freeCells : PtCells pBase freeRows frees freeAddrs
  freeKeys : freeRows.keys = freeAddrs.toFinset
  freeNodup : freeAddrs.Nodup
  remGCells : GuardCells pBase frame remG remGAddrs
  remPCells : PtCells pBase frame remP remPAddrs
  rCurG : s.reg gCurG = Arena.front remGAddrs .nil
  rCurP : s.reg gCurP = Arena.front remPAddrs .nil
  rHitHead : s.reg gHitHead = Arena.front hitAddrs .nil
  rHitTail : s.reg gHitTail = Arena.back hitAddrs .nil
  rFreeHead : s.reg gFreeHead = Arena.front freeAddrs .nil
  rFreeTail : s.reg gFreeTail = Arena.back freeAddrs .nil
  rNil : s.reg gNil = .nil
  rZero : s.reg gZero = .scalar 0
  rOne : s.reg gOne = .scalar 1

private theorem GuardInv.frameSub {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s) :
    HeapSub frame s.heap := by
  rw [inv.heap]
  exact heapSub_union_right (heapDisj_union_left inv.disjHFr inv.disjFFr)

private theorem GuardInv.freeSub {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s) :
    HeapSub freeRows s.heap := by
  rw [inv.heap]
  exact (heapSub_union_right inv.disjHF).trans (heapSub_union_left _ _)

private theorem GuardInv.hitSub {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s) :
    HeapSub hitRows s.heap := by
  rw [inv.heap]
  exact (heapSub_union_left _ _).trans (heapSub_union_left _ _)

private theorem GuardInv.size_eq {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s) :
    s.size = hitAddrs.length + freeAddrs.length + frame.keys.card := by
  rw [Store.size, inv.heap, heap_union_card (heapDisj_union_left inv.disjHFr inv.disjFFr),
    heap_union_card inv.disjHF, inv.hitKeys, inv.freeKeys,
    List.toFinset_card_of_nodup inv.hitNodup, List.toFinset_card_of_nodup inv.freeNodup]

private theorem gReg_ne {i j : Fin 16} (h : i ≠ j) : gReg i ≠ gReg j :=
  regNatAdd_ne_of_ne h

private theorem GuardInv.put_high {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s)
    {i : Fin 16} (hi : 9 ≤ i.val) (w : Word) :
    GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs (s.put (gReg i) w) := by
  have hne : ∀ j : Fin 16, j.val < 9 → gReg j ≠ gReg i := fun j hj =>
    gReg_ne (fun heq => by have := congrArg Fin.val heq; omega)
  exact ⟨inv.heap, inv.disjHF, inv.disjHFr, inv.disjFFr, inv.pBaseSub,
    inv.hitCells, inv.hitKeys, inv.hitNodup, inv.freeCells, inv.freeKeys, inv.freeNodup,
    inv.remGCells, inv.remPCells,
    (Function.update_of_ne (hne 0 (by decide)) ..).trans inv.rCurG,
    (Function.update_of_ne (hne 1 (by decide)) ..).trans inv.rCurP,
    (Function.update_of_ne (hne 2 (by decide)) ..).trans inv.rHitHead,
    (Function.update_of_ne (hne 4 (by decide)) ..).trans inv.rHitTail,
    (Function.update_of_ne (hne 3 (by decide)) ..).trans inv.rFreeHead,
    (Function.update_of_ne (hne 5 (by decide)) ..).trans inv.rFreeTail,
    (Function.update_of_ne (hne 6 (by decide)) ..).trans inv.rNil,
    (Function.update_of_ne (hne 7 (by decide)) ..).trans inv.rZero,
    (Function.update_of_ne (hne 8 (by decide)) ..).trans inv.rOne⟩

private theorem GuardInv.advanceP {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs : List ℕ}
    {frees : List TaggedPoint} {p : TaggedPoint} {ps : List TaggedPoint}
    {pa : ℕ} {pas : List ℕ} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs (p :: ps) (pa :: pas) s) :
    GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs ps pas (s.put gCurP (Arena.front pas .nil)) := by
  exact ⟨inv.heap, inv.disjHF, inv.disjHFr, inv.disjFFr, inv.pBaseSub,
    inv.hitCells, inv.hitKeys, inv.hitNodup, inv.freeCells, inv.freeKeys, inv.freeNodup,
    inv.remGCells, inv.remPCells.2,
    (Function.update_of_ne (gReg_ne (by decide) : gCurG ≠ gCurP) ..).trans inv.rCurG,
    Function.update_self ..,
    (Function.update_of_ne (gReg_ne (by decide) : gHitHead ≠ gCurP) ..).trans inv.rHitHead,
    (Function.update_of_ne (gReg_ne (by decide) : gHitTail ≠ gCurP) ..).trans inv.rHitTail,
    (Function.update_of_ne (gReg_ne (by decide) : gFreeHead ≠ gCurP) ..).trans inv.rFreeHead,
    (Function.update_of_ne (gReg_ne (by decide) : gFreeTail ≠ gCurP) ..).trans inv.rFreeTail,
    (Function.update_of_ne (gReg_ne (by decide) : gNil ≠ gCurP) ..).trans inv.rNil,
    (Function.update_of_ne (gReg_ne (by decide) : gZero ≠ gCurP) ..).trans inv.rZero,
    (Function.update_of_ne (gReg_ne (by decide) : gOne ≠ gCurP) ..).trans inv.rOne⟩

private theorem GuardInv.advanceG {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits : List SymCutGuard} {hitAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {g : SymCutGuard} {gs : List SymCutGuard}
    {ga : ℕ} {gas : List ℕ} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      (g :: gs) (ga :: gas) remP remPAddrs s) :
    GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      gs gas remP remPAddrs (s.put gCurG (Arena.front gas .nil)) := by
  exact ⟨inv.heap, inv.disjHF, inv.disjHFr, inv.disjFFr, inv.pBaseSub,
    inv.hitCells, inv.hitKeys, inv.hitNodup, inv.freeCells, inv.freeKeys, inv.freeNodup,
    inv.remGCells.2, inv.remPCells,
    Function.update_self ..,
    (Function.update_of_ne (gReg_ne (by decide) : gCurP ≠ gCurG) ..).trans inv.rCurP,
    (Function.update_of_ne (gReg_ne (by decide) : gHitHead ≠ gCurG) ..).trans inv.rHitHead,
    (Function.update_of_ne (gReg_ne (by decide) : gHitTail ≠ gCurG) ..).trans inv.rHitTail,
    (Function.update_of_ne (gReg_ne (by decide) : gFreeHead ≠ gCurG) ..).trans inv.rFreeHead,
    (Function.update_of_ne (gReg_ne (by decide) : gFreeTail ≠ gCurG) ..).trans inv.rFreeTail,
    (Function.update_of_ne (gReg_ne (by decide) : gNil ≠ gCurG) ..).trans inv.rNil,
    (Function.update_of_ne (gReg_ne (by decide) : gZero ≠ gCurG) ..).trans inv.rZero,
    (Function.update_of_ne (gReg_ne (by decide) : gOne ≠ gCurG) ..).trans inv.rOne⟩

private theorem appendPtCell_runs {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs : List ℕ}
    {frees : List TaggedPoint} {p : TaggedPoint} {ps : List TaggedPoint}
    {pa : ℕ} {pas : List ℕ} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs (p :: ps) (pa :: pas) s) :
    ∃ t freeRows' aNew,
      appendPtCell.Runs s t (appendPtScript.cost + 2) (s.size + 1) ∧
      GuardInv pBase frame hitRows freeRows' hits hitAddrs
        (frees ++ [p]) (freeAddrs ++ [aNew]) remG remGAddrs (p :: ps) (pa :: pas) t ∧
      t.reg gFlag = s.reg gFlag ∧
      t.reg gHitFlag = s.reg gHitFlag ∧
      t.reg gTargetX = s.reg gTargetX := by
  let aNew := s.heap.keys.sup Nat.succ
  have hfreshS : aNew ∉ s.heap.keys := fun hi =>
    Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have hfreshH : aNew ∉ hitRows := fun h => hfreshS (by
    rw [inv.heap, Finmap.keys_union, Finmap.keys_union]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finmap.mem_keys.mpr h)))
  have hfreshF : aNew ∉ freeRows := fun h => hfreshS (by
    rw [inv.heap, Finmap.keys_union, Finmap.keys_union]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finmap.mem_keys.mpr h)))
  have hfreshFr : aNew ∉ frame := fun h => hfreshS (by
    rw [inv.heap, Finmap.keys_union]
    exact Finset.mem_union_right _ (Finmap.mem_keys.mpr h))
  have hfreshAddrs : aNew ∉ freeAddrs := fun h => hfreshF (by
    rw [← Finmap.mem_keys, inv.freeKeys]; exact List.mem_toFinset.mpr h)
  let s1 : Store GuardRegs 10 :=
    ⟨Function.update s.reg gNew (.ptr aNew), s.heap.insert aNew (fun _ => .nil)⟩
  have hAlloc : (DCH.Unified.Barrier.allocReg gNew).Runs s s1 1 (s.size + 1) :=
    DCH.Unified.Barrier.allocReg_runs s gNew
  have hSize1 : s1.size = s.size + 1 := by
    change (s.heap.insert aNew _).keys.card = s.heap.keys.card + 1
    rw [heap_keys_insert, Finset.card_insert_of_notMem hfreshS]
  rcases inv.remPCells.1 with ⟨pRow, ptAddr, hpLk, _, hp1, _, hpt⟩
  have hpLkS : s.heap.lookup pa = some pRow := inv.frameSub _ _ hpLk
  have hpaNeNew : pa ≠ aNew := fun h => hfreshFr (h ▸ Finmap.mem_of_lookup_eq_some hpLk)
  let r0 : Fin 10 → Word := Function.update (fun _ => .nil) 0 (.scalar 0)
  let r1 : Fin 10 → Word := Function.update r0 1 (.ptr ptAddr)
  let rowNew : Fin 10 → Word := Function.update r1 2 .nil
  have hrow0 : rowNew 0 = .scalar 0 := by simp [rowNew, r1, r0]
  have hrow1 : rowNew 1 = .ptr ptAddr := by simp [rowNew, r1]
  have hrow2 : rowNew 2 = .nil := by simp [rowNew]
  let s2 : Store GuardRegs 10 := { s1 with heap := s1.heap.insert aNew r0 }
  let s3 : Store GuardRegs 10 := s2.put gTmp0 (.ptr ptAddr)
  let s4 : Store GuardRegs 10 := { s3 with heap := s3.heap.insert aNew r1 }
  let s5 : Store GuardRegs 10 := { s4 with heap := s4.heap.insert aNew rowNew }
  have hs5Heap : s5.heap = s.heap.insert aNew rowNew := by
    change (((s.heap.insert aNew _).insert aNew r0).insert aNew r1).insert aNew rowNew = _
    rw [heap_insert_insert, heap_insert_insert, heap_insert_insert]
  have hs1Zero : s1.reg gZero = .scalar 0 := by
    simpa [s1, Function.update_of_ne (gReg_ne (by decide) : gZero ≠ gNew)] using inv.rZero
  have hs1CurP : s1.reg gCurP = .ptr pa := by
    simpa [s1, Function.update_of_ne (gReg_ne (by decide) : gCurP ≠ gNew)] using inv.rCurP
  have hs1Nil : s1.reg gNil = .nil := by
    simpa [s1, Function.update_of_ne (gReg_ne (by decide) : gNil ≠ gNew)] using inv.rNil
  have hs1New : s1.reg gNew = .ptr aNew := Function.update_self ..
  have hs3New : s3.reg gNew = .ptr aNew := by
    simpa [s3, s2, Store.put, Function.update_of_ne (gReg_ne (by decide) : gNew ≠ gTmp0)] using hs1New
  have hs3Nil : s3.reg gNil = .nil := by
    simpa [s3, s2, Store.put, Function.update_of_ne (gReg_ne (by decide) : gNil ≠ gTmp0)] using hs1Nil
  have he1 : (scWrite gNew 0 gZero).exec s1 = some s2 := by
    simpa [s2, r0, hs1Zero] using scWrite_exec gNew 0 gZero s1 hs1New (Finmap.lookup_insert _)
  have he2 : (scRead gCurP 1 gTmp0).exec s2 = some s3 := by
    have hlk2 : s2.heap.lookup pa = some pRow := by
      change ((s.heap.insert aNew _).insert aNew r0).lookup pa = some pRow
      rw [heap_insert_insert, Finmap.lookup_insert_of_ne _ hpaNeNew, hpLkS]
    simpa [s3, hp1] using scRead_exec gCurP 1 gTmp0 s2 hs1CurP hlk2
  have he3 : (scWrite gNew 1 gTmp0).exec s3 = some s4 := by
    have hlk3 : s3.heap.lookup aNew = some r0 := Finmap.lookup_insert _
    simpa [s4, r1, s3, Store.put] using scWrite_exec gNew 1 gTmp0 s3 hs3New hlk3
  have hs4Nil : s4.reg gNil = .nil := hs3Nil
  have hs5Nil : s5.reg gNil = .nil := hs3Nil
  have hs5New : s5.reg gNew = .ptr aNew := hs3New
  have he4 : (scWrite gNew 2 gNil).exec s4 = some s5 := by
    have hlk4 : s4.heap.lookup aNew = some r1 := Finmap.lookup_insert _
    simpa [s5, rowNew, hs4Nil] using scWrite_exec gNew 2 gNil s4 hs3New hlk4
  have hs5FH : s5.reg gFreeHead = Arena.front freeAddrs .nil := by
    change Function.update (Function.update s.reg gNew (.ptr aNew)) gTmp0 (.ptr ptAddr) gFreeHead = _
    rw [Function.update_of_ne (gReg_ne (by decide) : gFreeHead ≠ gTmp0),
      Function.update_of_ne (gReg_ne (by decide) : gFreeHead ≠ gNew)]
    exact inv.rFreeHead
  have hs5FT : s5.reg gFreeTail = Arena.back freeAddrs .nil := by
    change Function.update (Function.update s.reg gNew (.ptr aNew)) gTmp0 (.ptr ptAddr) gFreeTail = _
    rw [Function.update_of_ne (gReg_ne (by decide) : gFreeTail ≠ gTmp0),
      Function.update_of_ne (gReg_ne (by decide) : gFreeTail ≠ gNew)]
    exact inv.rFreeTail
  have hs5Pres : ∀ r : Fin GuardRegs, r ≠ gNew → r ≠ gTmp0 → s5.reg r = s.reg r := by
    intro r h1 h2
    change Function.update (Function.update s.reg gNew (.ptr aNew)) gTmp0 (.ptr ptAddr) r = s.reg r
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hDisjFree' : ∀ fRows' : HeapFrame.Rows 10,
      fRows' = freeRows.insert aNew rowNew →
      s5.heap = hitRows ∪ fRows' ∪ frame ∧
      hitRows.Disjoint fRows' ∧ fRows'.Disjoint frame := by
    intro fRows' hf
    subst hf
    refine ⟨?_, heapDisj_symm (heap_insert_disjoint (heapDisj_symm inv.disjHF) hfreshH _),
      heap_insert_disjoint inv.disjFFr hfreshFr _⟩
    rw [hs5Heap, inv.heap, heap_insert_union_left, heap_insert_union_right hfreshH]
  cases freeAddrs with
  | nil =>
      cases frees with
      | cons _ _ => exact False.elim inv.freeCells
      | nil =>
          let t := (s5.put gFreeHead (.ptr aNew)).put gFreeTail (.ptr aNew)
          have hbr : (Script.branch (.equal gFreeHead gNil)
              (scSeq [scCopy gNew gFreeHead, scCopy gNew gFreeTail])
              (scSeq [scWrite gFreeTail 2 gNew, scCopy gNew gFreeTail])).exec s5 = some t := by
            have htest : (Comparison.equal gFreeHead gNil).target s5 = some true := by
              simp [Comparison.target, hs5FH, hs5Nil]
            simp [Script.exec, htest, scSeq, scCopy_exec, hs5New, t, Store.put]
          have hExec : appendPtScript.exec s1 = some t :=
            scSeq_cons_exec _ _ he1 (scSeq_cons_exec _ _ he2
              (scSeq_cons_exec _ _ he3 (scSeq_cons_exec _ _ he4 (scSeq_cons_exec _ _ hbr rfl))))
          have hSc := appendPtScript.sound gNil hExec
          have hSeq := Routine.seq_runs gNil hAlloc hSc.1
          rw [hSize1, max_self] at hSeq
          have hKeysEmpty : freeRows.keys = ∅ := by simpa using inv.freeKeys
          obtain ⟨hCells', hKeys', hNd'⟩ := PtCells.snoc_nil hKeysEmpty hpt hrow0 hrow1 hrow2
          obtain ⟨hHeap', hDisjHF', hDisjFFr'⟩ := hDisjFree' (freeRows.insert aNew rowNew) rfl
          have htPres : ∀ r : Fin GuardRegs, r ≠ gNew → r ≠ gTmp0 → r ≠ gFreeHead → r ≠ gFreeTail →
              t.reg r = s.reg r := by
            intro r h1 h2 h3 h4
            change Function.update (Function.update s5.reg gFreeHead (.ptr aNew))
              gFreeTail (.ptr aNew) r = s.reg r
            rw [Function.update_of_ne h4, Function.update_of_ne h3]
            exact hs5Pres r h1 h2
          refine ⟨t, freeRows.insert aNew rowNew, aNew, ?_, ?_,
            htPres gFlag (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)),
            htPres gHitFlag (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)),
            htPres gTargetX (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))⟩
          · exact hSeq.mono (by omega) le_rfl
          · refine ⟨hHeap', hDisjHF', inv.disjHFr, hDisjFFr', inv.pBaseSub,
              inv.hitCells, inv.hitKeys, inv.hitNodup,
              hCells', hKeys', hNd',
              inv.remGCells, inv.remPCells, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [htPres gCurG (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
              exact inv.rCurG
            · rw [htPres gCurP (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
              exact inv.rCurP
            · rw [htPres gHitHead (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
              exact inv.rHitHead
            · rw [htPres gHitTail (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
              exact inv.rHitTail
            · simp [t, Store.put]
            · simp [t, Store.put, Arena.back]
            · rw [htPres gNil (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
              exact inv.rNil
            · rw [htPres gZero (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
              exact inv.rZero
            · rw [htPres gOne (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
              exact inv.rOne
  | cons fb fbs =>
      have hne : fb :: fbs ≠ [] := by simp
      obtain ⟨last, lastRow, hback, hlastMem, hlastLk⟩ := inv.freeCells.last_row hne
      have hlastNeNew : last ≠ aNew := fun h => hfreshAddrs (h ▸ hlastMem)
      have hlastNotH : last ∉ hitRows := fun h =>
        inv.disjHF last h (Finmap.mem_of_lookup_eq_some hlastLk)
      have hlastNotFr : last ∉ frame := fun h =>
        inv.disjFFr last (Finmap.mem_of_lookup_eq_some hlastLk) h
      have hlastLkS5 : s5.heap.lookup last = some lastRow := by
        rw [hs5Heap, Finmap.lookup_insert_of_ne _ hlastNeNew]
        exact inv.freeSub _ _ hlastLk
      let s6 : Store GuardRegs 10 :=
        { s5 with heap := s5.heap.insert last (Function.update lastRow 2 (.ptr aNew)) }
      let t : Store GuardRegs 10 := s6.put gFreeTail (.ptr aNew)
      have hbr : (Script.branch (.equal gFreeHead gNil)
          (scSeq [scCopy gNew gFreeHead, scCopy gNew gFreeTail])
          (scSeq [scWrite gFreeTail 2 gNew, scCopy gNew gFreeTail])).exec s5 = some t := by
        have htest : (Comparison.equal gFreeHead gNil).target s5 = some false := by
          simp [Comparison.target, hs5FH, hs5Nil]
        have hw : (scWrite gFreeTail 2 gNew).exec s5 = some s6 := by
          simpa [s6, hs5New] using scWrite_exec gFreeTail 2 gNew s5 (hs5FT.trans hback) hlastLkS5
        have hs6New : s6.reg gNew = .ptr aNew := hs5New
        simp [Script.exec, htest, scSeq, hw, scCopy_exec, hs6New, t]
      have hExec : appendPtScript.exec s1 = some t :=
        scSeq_cons_exec _ _ he1 (scSeq_cons_exec _ _ he2
          (scSeq_cons_exec _ _ he3 (scSeq_cons_exec _ _ he4 (scSeq_cons_exec _ _ hbr rfl))))
      have hSc := appendPtScript.sound gNil hExec
      have hSeq := Routine.seq_runs gNil hAlloc hSc.1
      rw [hSize1, max_self] at hSeq
      let freeRows' := (freeRows.insert aNew rowNew).insert last (Function.update lastRow 2 (.ptr aNew))
      obtain ⟨hCells', hKeys', hNd'⟩ :=
        inv.freeCells.snoc_cons hne inv.freeNodup inv.freeKeys hfreshAddrs hback hlastLk
          hpt hrow0 hrow1 hrow2
      obtain ⟨hHeap5, hDisjHF5, hDisjFFr5⟩ := hDisjFree' (freeRows.insert aNew rowNew) rfl
      have hHeap' : t.heap = hitRows ∪ freeRows' ∪ frame := by
        change s5.heap.insert last (Function.update lastRow 2 (.ptr aNew)) = _
        rw [hHeap5, heap_insert_union_left, heap_insert_union_right hlastNotH]
      have hDisjHF' : hitRows.Disjoint freeRows' :=
        heapDisj_symm (heap_insert_disjoint (heapDisj_symm hDisjHF5) hlastNotH _)
      have hDisjFFr' : freeRows'.Disjoint frame :=
        heap_insert_disjoint hDisjFFr5 hlastNotFr _
      have htPres : ∀ r : Fin GuardRegs, r ≠ gNew → r ≠ gTmp0 → r ≠ gFreeTail → t.reg r = s.reg r := by
        intro r h1 h2 h3
        change Function.update s5.reg gFreeTail (.ptr aNew) r = s.reg r
        rw [Function.update_of_ne h3]
        exact hs5Pres r h1 h2
      refine ⟨t, freeRows', aNew, ?_, ?_,
        htPres gFlag (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)),
        htPres gHitFlag (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)),
        htPres gTargetX (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))⟩
      · exact hSeq.mono (by omega) le_rfl
      · refine ⟨hHeap', hDisjHF', inv.disjHFr, hDisjFFr', inv.pBaseSub,
          inv.hitCells, inv.hitKeys, inv.hitNodup,
          hCells', hKeys', hNd',
          inv.remGCells, inv.remPCells, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htPres gCurG (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
          exact inv.rCurG
        · rw [htPres gCurP (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
          exact inv.rCurP
        · rw [htPres gHitHead (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
          exact inv.rHitHead
        · rw [htPres gHitTail (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
          exact inv.rHitTail
        · rw [htPres gFreeHead (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)),
            inv.rFreeHead, front_append_singleton_of_ne_nil hne]
        · simpa [t, Store.put] using (back_append_singleton (fb :: fbs) aNew).symm
        · rw [htPres gNil (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
          exact inv.rNil
        · rw [htPres gZero (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
          exact inv.rZero
        · rw [htPres gOne (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
          exact inv.rOne

private theorem appendGuardCell_runs {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits : List SymCutGuard} {hitAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {g : SymCutGuard} {gs : List SymCutGuard}
    {ga : ℕ} {gas : List ℕ} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      (g :: gs) (ga :: gas) remP remPAddrs s) :
    ∃ t hitRows' aNew,
      appendGuardCell.Runs s t (appendGuardScript.cost + 2) (s.size + 1) ∧
      GuardInv pBase frame hitRows' freeRows (hits ++ [g]) (hitAddrs ++ [aNew])
        frees freeAddrs (g :: gs) (ga :: gas) remP remPAddrs t ∧
      t.reg gFlag = s.reg gFlag ∧
      t.reg gHitFlag = s.reg gHitFlag ∧
      t.reg gTargetX = s.reg gTargetX := by
  let aNew := s.heap.keys.sup Nat.succ
  have hfreshS : aNew ∉ s.heap.keys := fun hi =>
    Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have hfreshH : aNew ∉ hitRows := fun h => hfreshS (by
    rw [inv.heap, Finmap.keys_union, Finmap.keys_union]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finmap.mem_keys.mpr h)))
  have hfreshF : aNew ∉ freeRows := fun h => hfreshS (by
    rw [inv.heap, Finmap.keys_union, Finmap.keys_union]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finmap.mem_keys.mpr h)))
  have hfreshFr : aNew ∉ frame := fun h => hfreshS (by
    rw [inv.heap, Finmap.keys_union]
    exact Finset.mem_union_right _ (Finmap.mem_keys.mpr h))
  have hfreshAddrs : aNew ∉ hitAddrs := fun h => hfreshH (by
    rw [← Finmap.mem_keys, inv.hitKeys]; exact List.mem_toFinset.mpr h)
  let s1 : Store GuardRegs 10 :=
    ⟨Function.update s.reg gNew (.ptr aNew), s.heap.insert aNew (fun _ => .nil)⟩
  have hAlloc : (DCH.Unified.Barrier.allocReg gNew).Runs s s1 1 (s.size + 1) :=
    DCH.Unified.Barrier.allocReg_runs s gNew
  have hSize1 : s1.size = s.size + 1 := by
    change (s.heap.insert aNew _).keys.card = s.heap.keys.card + 1
    rw [heap_keys_insert, Finset.card_insert_of_notMem hfreshS]
  rcases inv.remGCells.1 with ⟨gRow, cutAddr, loAddr, hiAddr, hgLk, hg0, hg1, hg2, _, hcut, hlo, hhi⟩
  have hgLkS : s.heap.lookup ga = some gRow := inv.frameSub _ _ hgLk
  have hgaNeNew : ga ≠ aNew := fun h => hfreshFr (h ▸ Finmap.mem_of_lookup_eq_some hgLk)
  have hgLk1 : s1.heap.lookup ga = some gRow := by
    change (s.heap.insert aNew _).lookup ga = some gRow
    rw [Finmap.lookup_insert_of_ne _ hgaNeNew, hgLkS]
  let s2 := s1.put gTmp0 (.ptr cutAddr)
  let s3 := s2.put gTmp1 (.ptr loAddr)
  let s4 := s3.put gTmp2 (.ptr hiAddr)
  let r0 : Fin 10 → Word := Function.update (fun _ => .nil) 0 (.ptr cutAddr)
  let r1 : Fin 10 → Word := Function.update r0 1 (.ptr loAddr)
  let r2 : Fin 10 → Word := Function.update r1 2 (.ptr hiAddr)
  let rowNew : Fin 10 → Word := Function.update r2 3 .nil
  have hrow0 : rowNew 0 = .ptr cutAddr := by simp [rowNew, r2, r1, r0]
  have hrow1 : rowNew 1 = .ptr loAddr := by simp [rowNew, r2, r1]
  have hrow2 : rowNew 2 = .ptr hiAddr := by simp [rowNew, r2]
  have hrow3 : rowNew 3 = .nil := by simp [rowNew]
  let s5 : Store GuardRegs 10 := { s4 with heap := s4.heap.insert aNew r0 }
  let s6 : Store GuardRegs 10 := { s5 with heap := s5.heap.insert aNew r1 }
  let s7 : Store GuardRegs 10 := { s6 with heap := s6.heap.insert aNew r2 }
  let s8 : Store GuardRegs 10 := { s7 with heap := s7.heap.insert aNew rowNew }
  have hs8Heap : s8.heap = s.heap.insert aNew rowNew := by
    change ((((s.heap.insert aNew _).insert aNew r0).insert aNew r1).insert aNew r2).insert aNew rowNew = _
    rw [heap_insert_insert, heap_insert_insert, heap_insert_insert, heap_insert_insert]
  have hs1CurG : s1.reg gCurG = .ptr ga := by
    simpa [s1, Function.update_of_ne (gReg_ne (by decide) : gCurG ≠ gNew)] using inv.rCurG
  have hs2CurG : s2.reg gCurG = .ptr ga := by
    simpa [s2, Store.put, Function.update_of_ne (gReg_ne (by decide) : gCurG ≠ gTmp0)] using hs1CurG
  have hs3CurG : s3.reg gCurG = .ptr ga := by
    simpa [s3, Store.put, Function.update_of_ne (gReg_ne (by decide) : gCurG ≠ gTmp1)] using hs2CurG
  have hs4New : s4.reg gNew = .ptr aNew := by
    change Function.update (Function.update (Function.update (Function.update s.reg gNew (.ptr aNew))
      gTmp0 (.ptr cutAddr)) gTmp1 (.ptr loAddr)) gTmp2 (.ptr hiAddr) gNew = .ptr aNew
    simp only [Function.update_of_ne (gReg_ne (by decide) : gNew ≠ gTmp2),
      Function.update_of_ne (gReg_ne (by decide) : gNew ≠ gTmp1),
      Function.update_of_ne (gReg_ne (by decide) : gNew ≠ gTmp0), Function.update_self]
  have hs4T0 : s4.reg gTmp0 = .ptr cutAddr := by
    change Function.update (Function.update (Function.update (Function.update s.reg gNew (.ptr aNew))
      gTmp0 (.ptr cutAddr)) gTmp1 (.ptr loAddr)) gTmp2 (.ptr hiAddr) gTmp0 = .ptr cutAddr
    simp only [Function.update_of_ne (gReg_ne (by decide) : gTmp0 ≠ gTmp2),
      Function.update_of_ne (gReg_ne (by decide) : gTmp0 ≠ gTmp1), Function.update_self]
  have hs4T1 : s4.reg gTmp1 = .ptr loAddr := by
    change Function.update (Function.update (Function.update (Function.update s.reg gNew (.ptr aNew))
      gTmp0 (.ptr cutAddr)) gTmp1 (.ptr loAddr)) gTmp2 (.ptr hiAddr) gTmp1 = .ptr loAddr
    simp only [Function.update_of_ne (gReg_ne (by decide) : gTmp1 ≠ gTmp2), Function.update_self]
  have hs4T2 : s4.reg gTmp2 = .ptr hiAddr := Function.update_self ..
  have hs8Pres : ∀ r : Fin GuardRegs, r ≠ gNew → r ≠ gTmp0 → r ≠ gTmp1 → r ≠ gTmp2 →
      s8.reg r = s.reg r := by
    intro r h1 h2 h3 h4
    change Function.update (Function.update (Function.update (Function.update s.reg gNew (.ptr aNew))
      gTmp0 (.ptr cutAddr)) gTmp1 (.ptr loAddr)) gTmp2 (.ptr hiAddr) r = s.reg r
    rw [Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2, Function.update_of_ne h1]
  have hs4Nil : s4.reg gNil = .nil :=
    (hs8Pres gNil (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))).trans inv.rNil
  have hs5New : s5.reg gNew = .ptr aNew := hs4New
  have hs6New : s6.reg gNew = .ptr aNew := hs4New
  have hs7New : s7.reg gNew = .ptr aNew := hs4New
  have hs8New : s8.reg gNew = .ptr aNew := hs4New
  have hs5T1 : s5.reg gTmp1 = .ptr loAddr := hs4T1
  have hs6T2 : s6.reg gTmp2 = .ptr hiAddr := hs4T2
  have hs7Nil : s7.reg gNil = .nil := hs4Nil
  have hs8Nil : s8.reg gNil = .nil := hs4Nil
  have he1 : (scRead gCurG 0 gTmp0).exec s1 = some s2 := by
    simpa [s2, hg0] using scRead_exec gCurG 0 gTmp0 s1 hs1CurG hgLk1
  have he2 : (scRead gCurG 1 gTmp1).exec s2 = some s3 := by
    simpa [s3, hg1] using scRead_exec gCurG 1 gTmp1 s2 hs2CurG hgLk1
  have he3 : (scRead gCurG 2 gTmp2).exec s3 = some s4 := by
    simpa [s4, hg2] using scRead_exec gCurG 2 gTmp2 s3 hs3CurG hgLk1
  have he4 : (scWrite gNew 0 gTmp0).exec s4 = some s5 := by
    simpa [s5, r0, hs4T0] using scWrite_exec gNew 0 gTmp0 s4 hs4New (Finmap.lookup_insert _)
  have he5 : (scWrite gNew 1 gTmp1).exec s5 = some s6 := by
    simpa [s6, r1, hs5T1] using scWrite_exec gNew 1 gTmp1 s5 hs5New (Finmap.lookup_insert _)
  have he6 : (scWrite gNew 2 gTmp2).exec s6 = some s7 := by
    simpa [s7, r2, hs6T2] using scWrite_exec gNew 2 gTmp2 s6 hs6New (Finmap.lookup_insert _)
  have he7 : (scWrite gNew 3 gNil).exec s7 = some s8 := by
    simpa [s8, rowNew, hs7Nil] using scWrite_exec gNew 3 gNil s7 hs7New (Finmap.lookup_insert _)
  have hs8HH : s8.reg gHitHead = Arena.front hitAddrs .nil :=
    (hs8Pres gHitHead (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))).trans inv.rHitHead
  have hs8HT : s8.reg gHitTail = Arena.back hitAddrs .nil :=
    (hs8Pres gHitTail (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))).trans inv.rHitTail
  have hHeap8 : s8.heap = hitRows.insert aNew rowNew ∪ freeRows ∪ frame := by
    rw [hs8Heap, inv.heap, heap_insert_union_left, heap_insert_union_left]
  have hDisjHF8 : (hitRows.insert aNew rowNew).Disjoint freeRows :=
    heap_insert_disjoint inv.disjHF hfreshF _
  have hDisjHFr8 : (hitRows.insert aNew rowNew).Disjoint frame :=
    heap_insert_disjoint inv.disjHFr hfreshFr _
  cases hitAddrs with
  | nil =>
      cases hits with
      | cons _ _ => exact False.elim inv.hitCells
      | nil =>
          let t := (s8.put gHitHead (.ptr aNew)).put gHitTail (.ptr aNew)
          have hbr : (Script.branch (.equal gHitHead gNil)
              (scSeq [scCopy gNew gHitHead, scCopy gNew gHitTail])
              (scSeq [scWrite gHitTail 3 gNew, scCopy gNew gHitTail])).exec s8 = some t := by
            have htest : (Comparison.equal gHitHead gNil).target s8 = some true := by
              simp [Comparison.target, hs8HH, hs8Nil]
            simp [Script.exec, htest, scSeq, scCopy_exec, hs8New, t, Store.put]
          have hExec : appendGuardScript.exec s1 = some t :=
            scSeq_cons_exec _ _ he1 (scSeq_cons_exec _ _ he2
              (scSeq_cons_exec _ _ he3 (scSeq_cons_exec _ _ he4
                (scSeq_cons_exec _ _ he5 (scSeq_cons_exec _ _ he6
                  (scSeq_cons_exec _ _ he7 (scSeq_cons_exec _ _ hbr rfl)))))))
          have hSc := appendGuardScript.sound gNil hExec
          have hSeq := Routine.seq_runs gNil hAlloc hSc.1
          rw [hSize1, max_self] at hSeq
          have hKeysEmpty : hitRows.keys = ∅ := by simpa using inv.hitKeys
          obtain ⟨hCells', hKeys', hNd'⟩ :=
            GuardCells.snoc_nil hKeysEmpty hcut hlo hhi hrow0 hrow1 hrow2 hrow3
          have htPres : ∀ r : Fin GuardRegs, r ≠ gNew → r ≠ gTmp0 → r ≠ gTmp1 → r ≠ gTmp2 →
              r ≠ gHitHead → r ≠ gHitTail → t.reg r = s.reg r := by
            intro r h1 h2 h3 h4 h5 h6
            change Function.update (Function.update s8.reg gHitHead (.ptr aNew))
              gHitTail (.ptr aNew) r = s.reg r
            rw [Function.update_of_ne h6, Function.update_of_ne h5]
            exact hs8Pres r h1 h2 h3 h4
          refine ⟨t, hitRows.insert aNew rowNew, aNew, hSeq.mono (by omega) le_rfl, ?_,
            htPres gFlag (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)),
            htPres gHitFlag (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide)),
            htPres gTargetX (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))⟩
          refine ⟨hHeap8, hDisjHF8, hDisjHFr8, inv.disjFFr, inv.pBaseSub,
            hCells', hKeys', hNd',
            inv.freeCells, inv.freeKeys, inv.freeNodup, inv.remGCells, inv.remPCells,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [htPres gCurG (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
            exact inv.rCurG
          · rw [htPres gCurP (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
            exact inv.rCurP
          · simp [t, Store.put]
          · simp [t, Store.put, Arena.back]
          · rw [htPres gFreeHead (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
            exact inv.rFreeHead
          · rw [htPres gFreeTail (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
            exact inv.rFreeTail
          · rw [htPres gNil (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
            exact inv.rNil
          · rw [htPres gZero (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
            exact inv.rZero
          · rw [htPres gOne (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
              (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))]
            exact inv.rOne
  | cons hb hbs =>
      have hne : hb :: hbs ≠ [] := by simp
      obtain ⟨last, lastRow, hback, hlastMem, hlastLk⟩ := inv.hitCells.last_row hne
      have hlastNeNew : last ≠ aNew := fun h => hfreshAddrs (h ▸ hlastMem)
      have hlastNotF : last ∉ freeRows := fun h =>
        inv.disjHF last (Finmap.mem_of_lookup_eq_some hlastLk) h
      have hlastNotFr : last ∉ frame := fun h =>
        inv.disjHFr last (Finmap.mem_of_lookup_eq_some hlastLk) h
      have hlastLkS8 : s8.heap.lookup last = some lastRow := by
        rw [hs8Heap, Finmap.lookup_insert_of_ne _ hlastNeNew]
        exact inv.hitSub _ _ hlastLk
      let s9 : Store GuardRegs 10 :=
        { s8 with heap := s8.heap.insert last (Function.update lastRow 3 (.ptr aNew)) }
      let t : Store GuardRegs 10 := s9.put gHitTail (.ptr aNew)
      have hbr : (Script.branch (.equal gHitHead gNil)
          (scSeq [scCopy gNew gHitHead, scCopy gNew gHitTail])
          (scSeq [scWrite gHitTail 3 gNew, scCopy gNew gHitTail])).exec s8 = some t := by
        have htest : (Comparison.equal gHitHead gNil).target s8 = some false := by
          simp [Comparison.target, hs8HH, hs8Nil]
        have hw : (scWrite gHitTail 3 gNew).exec s8 = some s9 := by
          simpa [s9, hs8New] using scWrite_exec gHitTail 3 gNew s8 (hs8HT.trans hback) hlastLkS8
        have hs9New : s9.reg gNew = .ptr aNew := hs8New
        simp [Script.exec, htest, scSeq, hw, scCopy_exec, hs9New, t]
      have hExec : appendGuardScript.exec s1 = some t :=
        scSeq_cons_exec _ _ he1 (scSeq_cons_exec _ _ he2
          (scSeq_cons_exec _ _ he3 (scSeq_cons_exec _ _ he4
            (scSeq_cons_exec _ _ he5 (scSeq_cons_exec _ _ he6
              (scSeq_cons_exec _ _ he7 (scSeq_cons_exec _ _ hbr rfl)))))))
      have hSc := appendGuardScript.sound gNil hExec
      have hSeq := Routine.seq_runs gNil hAlloc hSc.1
      rw [hSize1, max_self] at hSeq
      let hitRows' := (hitRows.insert aNew rowNew).insert last (Function.update lastRow 3 (.ptr aNew))
      obtain ⟨hCells', hKeys', hNd'⟩ :=
        inv.hitCells.snoc_cons hne inv.hitNodup inv.hitKeys hfreshAddrs hback hlastLk
          hcut hlo hhi hrow0 hrow1 hrow2 hrow3
      have hHeap' : t.heap = hitRows' ∪ freeRows ∪ frame := by
        change s8.heap.insert last (Function.update lastRow 3 (.ptr aNew)) = _
        rw [hHeap8, heap_insert_union_left, heap_insert_union_left]
      have hDisjHF' : hitRows'.Disjoint freeRows :=
        heap_insert_disjoint hDisjHF8 hlastNotF _
      have hDisjHFr' : hitRows'.Disjoint frame :=
        heap_insert_disjoint hDisjHFr8 hlastNotFr _
      have htPres : ∀ r : Fin GuardRegs, r ≠ gNew → r ≠ gTmp0 → r ≠ gTmp1 → r ≠ gTmp2 →
          r ≠ gHitTail → t.reg r = s.reg r := by
        intro r h1 h2 h3 h4 h5
        change Function.update s8.reg gHitTail (.ptr aNew) r = s.reg r
        rw [Function.update_of_ne h5]
        exact hs8Pres r h1 h2 h3 h4
      refine ⟨t, hitRows', aNew, hSeq.mono (by omega) le_rfl, ?_,
        htPres gFlag (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide)),
        htPres gHitFlag (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide)),
        htPres gTargetX (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide))⟩
      refine ⟨hHeap', hDisjHF', hDisjHFr', inv.disjFFr, inv.pBaseSub,
        hCells', hKeys', hNd', inv.freeCells, inv.freeKeys, inv.freeNodup,
        inv.remGCells, inv.remPCells, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htPres gCurG (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide))]
        exact inv.rCurG
      · rw [htPres gCurP (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide))]
        exact inv.rCurP
      · rw [htPres gHitHead (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide)),
          inv.rHitHead, front_append_singleton_of_ne_nil hne]
      · simpa [t, Store.put] using (back_append_singleton (hb :: hbs) aNew).symm
      · rw [htPres gFreeHead (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide))]
        exact inv.rFreeHead
      · rw [htPres gFreeTail (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide))]
        exact inv.rFreeTail
      · rw [htPres gNil (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide))]
        exact inv.rNil
      · rw [htPres gZero (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide))]
        exact inv.rZero
      · rw [htPres gOne (gReg_ne (by decide)) (gReg_ne (by decide)) (gReg_ne (by decide))
          (gReg_ne (by decide)) (gReg_ne (by decide))]
        exact inv.rOne

private theorem guardPreLoop_body_runs {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {xAddr : ℕ} {xVal : SymX} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s)
    (hflag : s.reg gFlag = .scalar 1)
    (htgt : s.reg gTargetX = .ptr xAddr)
    (hx : SymXRow pBase xAddr xVal) :
    let pre := MarkerGap.readWhile (fun p => symLtX (.point p) xVal) remP
    ∃ t freeRows' newFreeAddrs remPAddrs',
      (Routine.repeatWhile (.equal gFlag gOne) gNil guardPreStep).Runs s t
        ((pre.taken.length + 1) * (guardStepClock + 2) + 1) (s.size + pre.taken.length) ∧
      GuardInv pBase frame hitRows freeRows' hits hitAddrs
        (frees ++ pre.taken) (freeAddrs ++ newFreeAddrs) remG remGAddrs pre.rest remPAddrs' t := by
  induction remP generalizing freeRows frees freeAddrs remPAddrs s with
  | nil =>
      cases remPAddrs with
      | cons _ _ => exact False.elim inv.remPCells
      | nil =>
          have hgo : (Comparison.equal gFlag gOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal gCurP gNil).target s = some true := by
            simp [Comparison.target, inv.rCurP, inv.rNil]
          let s1 := s.put gFlag (.scalar 0)
          have hstep1 : ((scCopy gZero gFlag).code gNil).Runs s s1 1 s.size := by
            have := (scCopy gZero gFlag).sound gNil (by simpa [s1, inv.rZero] using scCopy_exec gZero gFlag s)
            exact this.1
          have hbr : guardPreStep.Runs s s1 2 (max s.size s.size) :=
            Routine.branch_runs htest hstep1
          have hdone : (Comparison.equal gFlag gOne).target s1 = some false := by
            simp [Comparison.target, s1, Store.put, inv.rOne]
          have hloop := Routine.while_step hgo hbr
            (Routine.while_done (reg := gNil) (body := guardPreStep) hdone)
          have hinv1 := inv.put_high (i := 9) (by decide) (.scalar 0)
          refine ⟨s1, freeRows, [], [], ?_, by simpa [MarkerGap.readWhile] using hinv1⟩
          have hs1sz : s1.size = s.size := rfl
          exact hloop.mono (by simp [MarkerGap.readWhile, guardStepClock])
            (by simp [MarkerGap.readWhile, hs1sz])
  | cons p ps ih =>
      cases remPAddrs with
      | nil => exact False.elim inv.remPCells
      | cons pa pas =>
          have hgo : (Comparison.equal gFlag gOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal gCurP gNil).target s = some false := by
            simp [Comparison.target, inv.rCurP, inv.rNil]
          let s1 := (s.put gCmpLeft (.ptr pa)).put gCmpRight (.ptr xAddr)
          have hcpExec : (scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).exec s = some s1 := by
            have hTgt1 : (s.put gCmpLeft (.ptr pa)).reg gTargetX = .ptr xAddr := by
              simpa [Store.put, Function.update_of_ne (regCastAdd_ne_natAdd regLeft 15).symm] using htgt
            simp [scSeq, Script.exec, scCopy_exec, inv.rCurP, hTgt1, s1]
          have hcp := (scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).sound gNil hcpExec
          have hSymL : SymXRow s1.heap pa (.point p) :=
            inv.remPCells.head_symXRow (inv.pBaseSub.trans inv.frameSub) inv.frameSub
          have hSymR : SymXRow s1.heap xAddr xVal :=
            hx.mono (inv.pBaseSub.trans inv.frameSub)
          have hs1L : s1.reg gCmpLeft = .ptr pa := by
            have hne : gCmpLeft ≠ gCmpRight := fun h => by
              have := congrArg Fin.val h; simp [gCmpLeft, gCmpRight, regLeft, regRight, symReg] at this
            simp [s1, Store.put, Function.update_of_ne hne]
          have hs1R : s1.reg gCmpRight = .ptr xAddr := by simp [s1, Store.put]
          obtain ⟨s2, hcmpRun, hcmpHeap, hcmpOut, hcmpKeep⟩ :=
            symCmpX_bank_runs 16 s1 hSymL hSymR hs1L hs1R
          have hs2Keep : ∀ j : Fin 16, s2.reg (gReg j) = s.reg (gReg j) := by
            intro j
            rw [hcmpKeep j]
            change Function.update (Function.update s.reg gCmpLeft (.ptr pa))
              gCmpRight (.ptr xAddr) (gReg j) = s.reg (gReg j)
            rw [Function.update_of_ne (regCastAdd_ne_natAdd regRight j).symm,
              Function.update_of_ne (regCastAdd_ne_natAdd regLeft j).symm]
          have hs2Inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
              remG remGAddrs (p :: ps) (pa :: pas) s2 :=
            ⟨hcmpHeap.trans inv.heap, inv.disjHF, inv.disjHFr, inv.disjFFr, inv.pBaseSub,
              inv.hitCells, inv.hitKeys, inv.hitNodup, inv.freeCells, inv.freeKeys, inv.freeNodup,
              inv.remGCells, inv.remPCells,
              (hs2Keep 0).trans inv.rCurG, (hs2Keep 1).trans inv.rCurP,
              (hs2Keep 2).trans inv.rHitHead, (hs2Keep 4).trans inv.rHitTail,
              (hs2Keep 3).trans inv.rFreeHead, (hs2Keep 5).trans inv.rFreeTail,
              (hs2Keep 6).trans inv.rNil, (hs2Keep 7).trans inv.rZero,
              (hs2Keep 8).trans inv.rOne⟩
          have hs2Size : s2.size = s.size := congrArg (fun h => h.keys.card) hcmpHeap
          have hs1Size : s1.size = s.size := rfl
          cases hlt : symLtX (.point p) xVal with
          | false =>
              have hnotLt : ¬ (encode (symCmpX (.point p) xVal) < 0) := by
                rw [encode_lt_zero_iff]
                intro hEq
                simp [symLtX, hEq] at hlt
              have hbrTest : (Comparison.less gCmpOut gZero).target s2 = some false := by
                simp [Comparison.target, gCmpOut, hcmpOut, hs2Inv.rZero, hnotLt]
              let s3 := s2.put gFlag (.scalar 0)
              have hset0 := ((scCopy gZero gFlag).sound gNil
                (by simpa [s3, hs2Inv.rZero] using scCopy_exec gZero gFlag s2)).1
              have hbr1 := Routine.branch_runs (P := Routine.seq gNil appendPtCell ((scRead gCurP 2 gCurP).code gNil))
                hbrTest hset0
              have hbody := Routine.branch_runs (P := (scCopy gZero gFlag).code gNil) htest
                (Routine.seq_runs gNil hcp.1 (Routine.seq_runs gNil hcmpRun hbr1))
              have hdone : (Comparison.equal gFlag gOne).target s3 = some false := by
                simp [Comparison.target, s3, Store.put, hs2Inv.rOne]
              have hloop := Routine.while_step hgo hbody
                (Routine.while_done (reg := gNil) (body := guardPreStep) hdone)
              have hinv3 := hs2Inv.put_high (i := 9) (by decide) (.scalar 0)
              refine ⟨s3, freeRows, [], pa :: pas, ?_, by simpa [MarkerGap.readWhile, hlt] using hinv3⟩
              have hs3Size : (s2.put gFlag (.scalar 0)).size = s.size := hs2Size
              have hcpCost : (scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).cost = 4 := by decide
              have hset0Cost : (scCopy gZero gFlag).cost = 1 := rfl
              exact hloop.mono
                (by simp [MarkerGap.readWhile, hlt, guardStepClock, hcpCost, hset0Cost]; omega)
                (by simp [MarkerGap.readWhile, hlt, hs1Size, hs2Size, hs3Size])
          | true =>
              have hIsLt : encode (symCmpX (.point p) xVal) < 0 := by
                rw [encode_lt_zero_iff]
                simpa [symLtX] using hlt
              have hbrTest : (Comparison.less gCmpOut gZero).target s2 = some true := by
                simp [Comparison.target, gCmpOut, hcmpOut, hs2Inv.rZero, hIsLt]
              obtain ⟨s3, freeRows1, aNew, hAppRun, hAppInv, hs3Flag, _, hs3Tgt⟩ :=
                appendPtCell_runs hs2Inv
              rcases hAppInv.remPCells.1 with ⟨pRow, _, hpLk, _, _, hp2, _⟩
              have hpLk3 : s3.heap.lookup pa = some pRow := hAppInv.frameSub _ _ hpLk
              let s4 := s3.put gCurP (Arena.front pas .nil)
              have hAdv := ((scRead gCurP 2 gCurP).sound gNil
                (by simpa [s4, hp2] using scRead_exec gCurP 2 gCurP s3 hAppInv.rCurP hpLk3)).1
              have hbr1 := Routine.branch_runs (Q := (scCopy gZero gFlag).code gNil) hbrTest
                (Routine.seq_runs gNil hAppRun hAdv)
              have hbody := Routine.branch_runs (P := (scCopy gZero gFlag).code gNil) htest
                (Routine.seq_runs gNil hcp.1 (Routine.seq_runs gNil hcmpRun hbr1))
              have hinv4 := hAppInv.advanceP
              have hs4Flag : s4.reg gFlag = .scalar 1 := by
                rw [show s4.reg gFlag = s3.reg gFlag from
                  Function.update_of_ne (gReg_ne (by decide) : gFlag ≠ gCurP) ..,
                  hs3Flag, hs2Keep 9, hflag]
              have hs4Tgt : s4.reg gTargetX = .ptr xAddr := by
                rw [show s4.reg gTargetX = s3.reg gTargetX from
                  Function.update_of_ne (gReg_ne (by decide) : gTargetX ≠ gCurP) ..,
                  hs3Tgt, hs2Keep 15, htgt]
              obtain ⟨t, freeRows', tailAddrs, remPAddrs', hTailRun, hTailInv⟩ :=
                ih hinv4 hs4Flag hs4Tgt
              have hloop := Routine.while_step hgo hbody hTailRun
              have hs3Size : s3.size = s.size + 1 := by
                rw [hAppInv.size_eq, inv.size_eq, List.length_append]
                simp; omega
              have hs4Size : (s3.put gCurP (Arena.front pas .nil)).size = s.size + 1 := hs3Size
              have hcpCost : (scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).cost = 4 := by decide
              have hRdCost : (scRead gCurP 2 gCurP).cost = 1 := rfl
              have hStepBound : symCmpXClock + appendPtScript.cost + 20 ≤ guardStepClock := by
                unfold guardStepClock; omega
              refine ⟨t, freeRows', aNew :: tailAddrs, remPAddrs', ?_, ?_⟩
              · exact hloop.mono
                  (by simp only [MarkerGap.readWhile, hlt, ite_true, List.length_cons,
                    hcpCost, hRdCost, Nat.add_mul]; omega)
                  (by simp only [MarkerGap.readWhile, hlt, ite_true, List.length_cons,
                    hs1Size, hs2Size, hs3Size, hs4Size]; omega)
              · simpa [MarkerGap.readWhile, hlt, List.append_assoc] using hTailInv

private theorem guardMidLoop_body_runs {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {xAddr : ℕ} {xVal : SymX}
    {hitInit : Bool} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s)
    (hflag : s.reg gFlag = .scalar 1)
    (hhit : s.reg gHitFlag = if hitInit then .scalar 1 else .scalar 0)
    (htgt : s.reg gTargetX = .ptr xAddr)
    (hx : SymXRow pBase xAddr xVal) :
    let mid := MarkerGap.readWhile (fun p => symLeX (.point p) xVal) remP
    ∃ t remPAddrs',
      (Routine.repeatWhile (.equal gFlag gOne) gNil guardMidStep).Runs s t
        ((mid.taken.length + 1) * (guardStepClock + 2) + 1) s.size ∧
      GuardInv pBase frame hitRows freeRows hits hitAddrs
        frees freeAddrs remG remGAddrs mid.rest remPAddrs' t ∧
      t.reg gHitFlag = if (hitInit || !mid.taken.isEmpty) then .scalar 1 else .scalar 0 := by
  induction remP generalizing hitInit remPAddrs s with
  | nil =>
      cases remPAddrs with
      | cons _ _ => exact False.elim inv.remPCells
      | nil =>
          have hgo : (Comparison.equal gFlag gOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal gCurP gNil).target s = some true := by
            simp [Comparison.target, inv.rCurP, inv.rNil]
          let s1 := s.put gFlag (.scalar 0)
          have hstep1 := ((scCopy gZero gFlag).sound gNil
            (by simpa [s1, inv.rZero] using scCopy_exec gZero gFlag s)).1
          have hbr : guardMidStep.Runs s s1 2 (max s.size s.size) :=
            Routine.branch_runs htest hstep1
          have hdone : (Comparison.equal gFlag gOne).target s1 = some false := by
            simp [Comparison.target, s1, Store.put, inv.rOne]
          have hloop := Routine.while_step hgo hbr
            (Routine.while_done (reg := gNil) (body := guardMidStep) hdone)
          have hinv1 := inv.put_high (i := 9) (by decide) (.scalar 0)
          have hs1Hit : s1.reg gHitFlag = if hitInit then .scalar 1 else .scalar 0 := by
            simpa [s1, Store.put, Function.update_of_ne (gReg_ne (by decide) : gHitFlag ≠ gFlag)] using hhit
          refine ⟨s1, [], ?_, hinv1, by simpa [MarkerGap.readWhile] using hs1Hit⟩
          have hs1sz : s1.size = s.size := rfl
          exact hloop.mono (by simp [MarkerGap.readWhile, guardStepClock])
            (by simp [hs1sz])
  | cons p ps ih =>
      cases remPAddrs with
      | nil => exact False.elim inv.remPCells
      | cons pa pas =>
          have hgo : (Comparison.equal gFlag gOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal gCurP gNil).target s = some false := by
            simp [Comparison.target, inv.rCurP, inv.rNil]
          let s1 := (s.put gCmpLeft (.ptr pa)).put gCmpRight (.ptr xAddr)
          have hcpExec : (scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).exec s = some s1 := by
            have hTgt1 : (s.put gCmpLeft (.ptr pa)).reg gTargetX = .ptr xAddr := by
              simpa [Store.put, Function.update_of_ne (regCastAdd_ne_natAdd regLeft 15).symm] using htgt
            simp [scSeq, Script.exec, scCopy_exec, inv.rCurP, hTgt1, s1]
          have hcp := (scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).sound gNil hcpExec
          have hSymL : SymXRow s1.heap pa (.point p) :=
            inv.remPCells.head_symXRow (inv.pBaseSub.trans inv.frameSub) inv.frameSub
          have hSymR : SymXRow s1.heap xAddr xVal :=
            hx.mono (inv.pBaseSub.trans inv.frameSub)
          have hs1L : s1.reg gCmpLeft = .ptr pa := by
            have hne : gCmpLeft ≠ gCmpRight := fun h => by
              have := congrArg Fin.val h; simp [gCmpLeft, gCmpRight, regLeft, regRight, symReg] at this
            simp [s1, Store.put, Function.update_of_ne hne]
          have hs1R : s1.reg gCmpRight = .ptr xAddr := by simp [s1, Store.put]
          obtain ⟨s2, hcmpRun, hcmpHeap, hcmpOut, hcmpKeep⟩ :=
            symCmpX_bank_runs 16 s1 hSymL hSymR hs1L hs1R
          have hs2Keep : ∀ j : Fin 16, s2.reg (gReg j) = s.reg (gReg j) := by
            intro j
            rw [hcmpKeep j]
            change Function.update (Function.update s.reg gCmpLeft (.ptr pa))
              gCmpRight (.ptr xAddr) (gReg j) = s.reg (gReg j)
            rw [Function.update_of_ne (regCastAdd_ne_natAdd regRight j).symm,
              Function.update_of_ne (regCastAdd_ne_natAdd regLeft j).symm]
          have hs2Inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
              remG remGAddrs (p :: ps) (pa :: pas) s2 :=
            ⟨hcmpHeap.trans inv.heap, inv.disjHF, inv.disjHFr, inv.disjFFr, inv.pBaseSub,
              inv.hitCells, inv.hitKeys, inv.hitNodup, inv.freeCells, inv.freeKeys, inv.freeNodup,
              inv.remGCells, inv.remPCells,
              (hs2Keep 0).trans inv.rCurG, (hs2Keep 1).trans inv.rCurP,
              (hs2Keep 2).trans inv.rHitHead, (hs2Keep 4).trans inv.rHitTail,
              (hs2Keep 3).trans inv.rFreeHead, (hs2Keep 5).trans inv.rFreeTail,
              (hs2Keep 6).trans inv.rNil, (hs2Keep 7).trans inv.rZero,
              (hs2Keep 8).trans inv.rOne⟩
          have hs2Size : s2.size = s.size := congrArg (fun h => h.keys.card) hcmpHeap
          have hs1Size : s1.size = s.size := rfl
          have hcpCost : (scSeq [scCopy gCurP gCmpLeft, scCopy gTargetX gCmpRight]).cost = 4 := by decide
          cases hle : symLeX (.point p) xVal with
          | false =>
              have hIsGt : 0 < encode (symCmpX (.point p) xVal) := by
                rw [zero_lt_encode_iff]
                simpa [symLeX] using hle
              have hbrTest : (Comparison.less gZero gCmpOut).target s2 = some true := by
                simp [Comparison.target, gCmpOut, hcmpOut, hs2Inv.rZero, hIsGt]
              let s3 := s2.put gFlag (.scalar 0)
              have hset0 := ((scCopy gZero gFlag).sound gNil
                (by simpa [s3, hs2Inv.rZero] using scCopy_exec gZero gFlag s2)).1
              have hbr1 := Routine.branch_runs
                (Q := (scSeq [scCopy gOne gHitFlag, scRead gCurP 2 gCurP]).code gNil) hbrTest hset0
              have hbody := Routine.branch_runs (P := (scCopy gZero gFlag).code gNil) htest
                (Routine.seq_runs gNil hcp.1 (Routine.seq_runs gNil hcmpRun hbr1))
              have hdone : (Comparison.equal gFlag gOne).target s3 = some false := by
                simp [Comparison.target, s3, Store.put, hs2Inv.rOne]
              have hloop := Routine.while_step hgo hbody
                (Routine.while_done (reg := gNil) (body := guardMidStep) hdone)
              have hinv3 := hs2Inv.put_high (i := 9) (by decide) (.scalar 0)
              have hs3Hit : s3.reg gHitFlag = if hitInit then .scalar 1 else .scalar 0 := by
                rw [show s3.reg gHitFlag = s2.reg gHitFlag from
                  Function.update_of_ne (gReg_ne (by decide) : gHitFlag ≠ gFlag) ..,
                  hs2Keep 10, hhit]
              refine ⟨s3, pa :: pas, ?_, by simpa [MarkerGap.readWhile, hle] using hinv3,
                by simpa [MarkerGap.readWhile, hle] using hs3Hit⟩
              have hs3Size : (s2.put gFlag (.scalar 0)).size = s.size := hs2Size
              have hset0Cost : (scCopy gZero gFlag).cost = 1 := rfl
              exact hloop.mono
                (by simp [MarkerGap.readWhile, hle, guardStepClock, hcpCost, hset0Cost]; omega)
                (by simp [hs1Size, hs2Size, hs3Size])
          | true =>
              have hNotGt : ¬ (0 < encode (symCmpX (.point p) xVal)) := by
                rw [zero_lt_encode_iff]
                intro hEq
                simp [symLeX, hEq] at hle
              have hbrTest : (Comparison.less gZero gCmpOut).target s2 = some false := by
                simp [Comparison.target, gCmpOut, hcmpOut, hs2Inv.rZero, hNotGt]
              rcases hs2Inv.remPCells.1 with ⟨pRow, _, hpLk, _, _, hp2, _⟩
              have hpLk2 : s2.heap.lookup pa = some pRow := hs2Inv.frameSub _ _ hpLk
              let s3 := (s2.put gHitFlag (.scalar 1)).put gCurP (Arena.front pas .nil)
              have hadvExec : (scSeq [scCopy gOne gHitFlag, scRead gCurP 2 gCurP]).exec s2 = some s3 := by
                have hCur2 : (s2.put gHitFlag (.scalar 1)).reg gCurP = .ptr pa := by
                  simpa [Store.put, Function.update_of_ne (gReg_ne (by decide) : gCurP ≠ gHitFlag)] using hs2Inv.rCurP
                have hRd := scRead_exec gCurP 2 gCurP (s2.put gHitFlag (.scalar 1)) hCur2 hpLk2
                simp [scSeq, Script.exec, scCopy_exec, hs2Inv.rOne, hRd, hp2, s3]
              have hadv := (scSeq [scCopy gOne gHitFlag, scRead gCurP 2 gCurP]).sound gNil hadvExec
              have hbr1 := Routine.branch_runs (P := (scCopy gZero gFlag).code gNil) hbrTest hadv.1
              have hbody := Routine.branch_runs (P := (scCopy gZero gFlag).code gNil) htest
                (Routine.seq_runs gNil hcp.1 (Routine.seq_runs gNil hcmpRun hbr1))
              have hinv3 := (hs2Inv.put_high (i := 10) (by decide) (.scalar 1)).advanceP
              have hs3Flag : s3.reg gFlag = .scalar 1 := by
                simpa [s3, Store.put] using (hs2Keep 9).trans hflag
              have hs3Hit : s3.reg gHitFlag = .scalar 1 := by
                simp [s3, Store.put]
              have hs3Tgt : s3.reg gTargetX = .ptr xAddr := by
                simpa [s3, Store.put] using (hs2Keep 15).trans htgt
              obtain ⟨t, remPAddrs', hTailRun, hTailInv, htHit⟩ :=
                ih (hitInit := true) hinv3 hs3Flag (by simpa using hs3Hit) hs3Tgt
              have hloop := Routine.while_step hgo hbody hTailRun
              have hs3Size : ((s2.put (gReg 10) (.scalar 1)).put gCurP (Arena.front pas .nil)).size = s.size := hs2Size
              have hadvCost : (scSeq [scCopy gOne gHitFlag, scRead gCurP 2 gCurP]).cost = 4 := by decide
              have hStepBound : symCmpXClock + 20 ≤ guardStepClock := by
                unfold guardStepClock; omega
              refine ⟨t, remPAddrs', ?_, by simpa [MarkerGap.readWhile, hle] using hTailInv,
                by simpa [MarkerGap.readWhile, hle] using htHit⟩
              exact hloop.mono
                (by simp only [MarkerGap.readWhile, hle, ite_true, List.length_cons,
                  hcpCost, hadvCost, Nat.add_mul]; omega)
                (by simp only [hs1Size, hs2Size, hs3Size]; omega)

private theorem guardTailLoop_runs {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s) :
    ∃ t freeRows' newFreeAddrs,
      guardTailLoop.Runs s t ((remP.length + 1) * (guardStepClock + 2) + 4)
        (s.size + remP.length) ∧
      GuardInv pBase frame hitRows freeRows' hits hitAddrs
        (frees ++ remP) (freeAddrs ++ newFreeAddrs) remG remGAddrs [] [] t := by
  let s0 := s.put gFlag (.scalar 1)
  have hInit := ((scCopy gOne gFlag).sound gNil
    (by simpa [s0, inv.rOne] using scCopy_exec gOne gFlag s)).1
  have hinv0 := inv.put_high (i := 9) (by decide) (.scalar 1)
  suffices hBody : ∀ (P : List TaggedPoint) (pAddrs : List ℕ)
      (fRows : HeapFrame.Rows 10) (fs : List TaggedPoint) (fAddrs : List ℕ)
      (st : Store GuardRegs 10),
      GuardInv pBase frame hitRows fRows hits hitAddrs fs fAddrs remG remGAddrs P pAddrs st →
      st.reg gFlag = .scalar 1 →
      ∃ t fRows' newFAddrs,
        (Routine.repeatWhile (.equal gFlag gOne) gNil guardTailStep).Runs st t
          ((P.length + 1) * (guardStepClock + 2) + 1) (st.size + P.length) ∧
        GuardInv pBase frame hitRows fRows' hits hitAddrs
          (fs ++ P) (fAddrs ++ newFAddrs) remG remGAddrs [] [] t by
    obtain ⟨t, freeRows', newAddrs, hRun, hInv⟩ :=
      hBody remP remPAddrs freeRows frees freeAddrs s0 hinv0 (Function.update_self ..)
    have hSeq := Routine.seq_runs gNil hInit hRun
    have hs0sz : s0.size = s.size := rfl
    have hInitCost : (scCopy gOne gFlag).cost = 1 := rfl
    refine ⟨t, freeRows', newAddrs, ?_, hInv⟩
    exact hSeq.mono (by rw [hInitCost]; omega) (by simp [hs0sz])
  intro P
  induction P with
  | nil =>
      intro pAddrs fRows fs fAddrs st inv' hfl
      cases pAddrs with
      | cons _ _ => exact False.elim inv'.remPCells
      | nil =>
          have hgo : (Comparison.equal gFlag gOne).target st = some true := by
            simp [Comparison.target, hfl, inv'.rOne]
          have htest : (Comparison.equal gCurP gNil).target st = some true := by
            simp [Comparison.target, inv'.rCurP, inv'.rNil]
          let st1 := st.put gFlag (.scalar 0)
          have hstep := ((scCopy gZero gFlag).sound gNil
            (by simpa [st1, inv'.rZero] using scCopy_exec gZero gFlag st)).1
          have hbr : guardTailStep.Runs st st1 2 (max st.size st.size) :=
            Routine.branch_runs htest hstep
          have hdone : (Comparison.equal gFlag gOne).target st1 = some false := by
            simp [Comparison.target, st1, Store.put, inv'.rOne]
          have hloop := Routine.while_step hgo hbr
            (Routine.while_done (reg := gNil) (body := guardTailStep) hdone)
          have hinv1 := inv'.put_high (i := 9) (by decide) (.scalar 0)
          refine ⟨st1, fRows, [], ?_, by simpa using hinv1⟩
          exact hloop.mono (by simp [guardStepClock]) (by simp [st1, Store.size, Store.put])
  | cons p ps ih =>
      intro pAddrs fRows fs fAddrs st inv' hfl
      cases pAddrs with
      | nil => exact False.elim inv'.remPCells
      | cons pa pas =>
          have hgo : (Comparison.equal gFlag gOne).target st = some true := by
            simp [Comparison.target, hfl, inv'.rOne]
          have htest : (Comparison.equal gCurP gNil).target st = some false := by
            simp [Comparison.target, inv'.rCurP, inv'.rNil]
          obtain ⟨st1, fRows1, aNew, hAppRun, hAppInv, hst1Flag, _, _⟩ := appendPtCell_runs inv'
          rcases hAppInv.remPCells.1 with ⟨pRow, _, hpLk, _, _, hp2, _⟩
          have hpLk1 : st1.heap.lookup pa = some pRow := hAppInv.frameSub _ _ hpLk
          let st2 := st1.put gCurP (Arena.front pas .nil)
          have hAdv := ((scRead gCurP 2 gCurP).sound gNil
            (by simpa [st2, hp2] using scRead_exec gCurP 2 gCurP st1 hAppInv.rCurP hpLk1)).1
          have hbr := Routine.branch_runs (P := (scCopy gZero gFlag).code gNil) htest
            (Routine.seq_runs gNil hAppRun hAdv)
          have hinv2 := hAppInv.advanceP
          have hst2Flag : st2.reg gFlag = .scalar 1 := by
            rw [show st2.reg gFlag = st1.reg gFlag from
              Function.update_of_ne (gReg_ne (by decide) : gFlag ≠ gCurP) .., hst1Flag, hfl]
          obtain ⟨t, fRows', tailAddrs, hTailRun, hTailInv⟩ :=
            ih pas fRows1 (fs ++ [p]) (fAddrs ++ [aNew]) st2 hinv2 hst2Flag
          have hloop := Routine.while_step hgo hbr hTailRun
          have hst1sz : st1.size = st.size + 1 := by
            rw [hAppInv.size_eq, inv'.size_eq, List.length_append]; simp; omega
          have hst2sz : st2.size = st.size + 1 := hst1sz
          have hst2sz' : (st1.put gCurP (Arena.front pas .nil)).size = st.size + 1 := hst1sz
          have hRdCost : (scRead gCurP 2 gCurP).cost = 1 := rfl
          have hStepBound : appendPtScript.cost + 10 ≤ guardStepClock := by
            unfold guardStepClock; omega
          refine ⟨t, fRows', aNew :: tailAddrs, ?_, by simpa [List.append_assoc] using hTailInv⟩
          exact hloop.mono (by simp only [List.length_cons, hRdCost, Nat.add_mul]; omega)
            (by simp only [List.length_cons, hst1sz, hst2sz, hst2sz']; omega)

private theorem guardOuterLoop_runs {pBase frame hitRows freeRows : HeapFrame.Rows 10}
    {hits remG : List SymCutGuard} {hitAddrs remGAddrs freeAddrs remPAddrs : List ℕ}
    {frees remP : List TaggedPoint} {s : Store GuardRegs 10}
    (inv : GuardInv pBase frame hitRows freeRows hits hitAddrs frees freeAddrs
      remG remGAddrs remP remPAddrs s)
    (hflag : s.reg gFlag = .scalar 1) :
    ∃ t hitRows' freeRows' newHitAddrs newFreeAddrs freesMid remPEnd remPEndAddrs,
      (Routine.repeatWhile (.equal gFlag gOne) gNil guardOuterStep).Runs s t
        ((3 * remG.length + (remP.length - remPEnd.length) + 1) * (guardStepClock + 10) + 1)
        (s.size + (symGuardScan remG remP).1.length + freesMid.length) ∧
      GuardInv pBase frame hitRows' freeRows'
        (hits ++ (symGuardScan remG remP).1) (hitAddrs ++ newHitAddrs)
        (frees ++ freesMid) (freeAddrs ++ newFreeAddrs) [] [] remPEnd remPEndAddrs t ∧
      freesMid ++ remPEnd = (symGuardScan remG remP).2 ∧
      remPEnd.length ≤ remP.length := by
  induction remG generalizing hitRows freeRows hits hitAddrs frees freeAddrs remGAddrs remP remPAddrs s with
  | nil =>
      cases remGAddrs with
      | cons _ _ => exact False.elim inv.remGCells
      | nil =>
          have hgo : (Comparison.equal gFlag gOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal gCurG gNil).target s = some true := by
            simp [Comparison.target, inv.rCurG, inv.rNil]
          let s1 := s.put gFlag (.scalar 0)
          have hstep := ((scCopy gZero gFlag).sound gNil
            (by simpa [s1, inv.rZero] using scCopy_exec gZero gFlag s)).1
          have hbr : guardOuterStep.Runs s s1 2 (max s.size s.size) :=
            Routine.branch_runs htest hstep
          have hdone : (Comparison.equal gFlag gOne).target s1 = some false := by
            simp [Comparison.target, s1, Store.put, inv.rOne]
          have hloop := Routine.while_step hgo hbr
            (Routine.while_done (reg := gNil) (body := guardOuterStep) hdone)
          have hinv1 := inv.put_high (i := 9) (by decide) (.scalar 0)
          refine ⟨s1, hitRows, freeRows, [], [], [], remP, remPAddrs, ?_,
            by simpa [symGuardScan] using hinv1, by simp [symGuardScan], le_rfl⟩
          exact hloop.mono (by simp [guardStepClock])
            (by simp [symGuardScan, s1, Store.size, Store.put])
  | cons g gs ih =>
      cases remGAddrs with
      | nil => exact False.elim inv.remGCells
      | cons ga gas =>
          have hgo : (Comparison.equal gFlag gOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal gCurG gNil).target s = some false := by
            simp [Comparison.target, inv.rCurG, inv.rNil]
          rcases inv.remGCells.1 with ⟨gRow, cutAddr, loAddr, hiAddr, hgLk, hg0, hg1, hg2, hg3, hcut, hlo, hhi⟩
          -- Step 1: read loAddr into gTargetX
          let s1 := s.put gTargetX (.ptr loAddr)
          have hRdLo := ((scRead gCurG 1 gTargetX).sound gNil
            (by simpa [s1, hg1] using scRead_exec gCurG 1 gTargetX s inv.rCurG (inv.frameSub _ _ hgLk))).1
          have hinv1 := inv.put_high (i := 15) (by decide) (.ptr loAddr)
          -- Step 2: guardPreLoop
          let s1' := s1.put gFlag (.scalar 1)
          have hs1One : s1.reg gOne = .scalar 1 := hinv1.rOne
          have hPreInit : ((scCopy gOne gFlag).code gNil).Runs s1 s1' 1 s1.size :=
            ((scCopy gOne gFlag).sound gNil
              (by simpa [s1', hs1One] using scCopy_exec gOne gFlag s1)).1
          have hinv1' : GuardInv pBase frame hitRows freeRows hits hitAddrs
              frees freeAddrs (g :: gs) (ga :: gas) remP remPAddrs s1' :=
            hinv1.put_high (i := 9) (by decide) (.scalar 1)
          have hs1'Tgt : s1'.reg gTargetX = .ptr loAddr := by
            simp [s1', s1, Store.put]
          let pre := MarkerGap.readWhile (fun p => symLtX (.point p) g.lo) remP
          obtain ⟨s2, freeRows1, preFAddrs, preRestAddrs, hPreBody, hinv2⟩ :=
            guardPreLoop_body_runs hinv1' (by simp [s1', Store.put]) hs1'Tgt hlo
          have hPreRun : guardPreLoop.Runs s1 s2 ((pre.taken.length + 1) * (guardStepClock + 2) + 3)
              (s.size + pre.taken.length) := by
            have hs := Routine.seq_runs gNil hPreInit hPreBody
            have hsz1 : s1.size = s.size := rfl
            have hsz1' : s1'.size = s.size := rfl
            refine hs.mono ?_ ?_
            · change 1 + 1 + ((pre.taken.length + 1) * (guardStepClock + 2) + 1) ≤ _
              omega
            · change max s1.size (s1'.size + pre.taken.length) ≤ _
              simp [hsz1, hsz1']
          -- Step 3: read hiAddr into gTargetX
          let s3 := s2.put gTargetX (.ptr hiAddr)
          have hRdHi := ((scRead gCurG 2 gTargetX).sound gNil
            (by simpa [s3, hg2] using scRead_exec gCurG 2 gTargetX s2 hinv2.rCurG (hinv2.frameSub _ _ hgLk))).1
          have hinv3 := hinv2.put_high (i := 15) (by decide) (.ptr hiAddr)
          -- Step 4: guardMidLoop
          let s3' := (s3.put gHitFlag (.scalar 0)).put gFlag (.scalar 1)
          have hMidInitExec : (scSeq [scCopy gZero gHitFlag, scCopy gOne gFlag]).exec s3 = some s3' := by
            have h1 : (s3.put gHitFlag (.scalar 0)).reg gOne = .scalar 1 :=
              (Function.update_of_ne (gReg_ne (by decide) : gOne ≠ gHitFlag) ..).trans hinv3.rOne
            have h0 : s3.reg gZero = .scalar 0 := hinv3.rZero
            simp [scSeq, Script.exec, scCopy_exec, h0, h1, s3']
          have hMidInit := (scSeq [scCopy gZero gHitFlag, scCopy gOne gFlag]).sound gNil hMidInitExec
          have hinv3' : GuardInv pBase frame hitRows freeRows1 hits hitAddrs
              (frees ++ pre.taken) (freeAddrs ++ preFAddrs) (g :: gs) (ga :: gas)
              pre.rest preRestAddrs s3' :=
            (hinv3.put_high (i := 10) (by decide) (.scalar 0)).put_high (i := 9) (by decide) (.scalar 1)
          have hs3'Hit : s3'.reg gHitFlag = if false then .scalar 1 else .scalar 0 := by
            simp [s3', Store.put]
          have hs3'Tgt : s3'.reg gTargetX = .ptr hiAddr := by
            simp [s3', s3, Store.put]
          let mid := MarkerGap.readWhile (fun p => symLeX (.point p) g.hi) pre.rest
          obtain ⟨s4, midRestAddrs, hMidBody, hinv4, hs4Hit⟩ :=
            guardMidLoop_body_runs (hitInit := false) hinv3' (by simp [s3', Store.put]) hs3'Hit hs3'Tgt hhi
          have hMidInitCost : (scSeq [scCopy gZero gHitFlag, scCopy gOne gFlag]).cost = 4 := by decide
          have hPreAddrsLen : preFAddrs.length = pre.taken.length := by
            have hl1 : (freeAddrs ++ preFAddrs).length = (frees ++ pre.taken).length :=
              hinv2.freeCells.length_eq
            have hl2 := inv.freeCells.length_eq
            simp only [List.length_append] at hl1
            omega
          have hs2Size : s2.size = s.size + pre.taken.length := by
            rw [hinv2.size_eq, inv.size_eq, List.length_append, hPreAddrsLen]
            omega
          have hs3Size : s3.size = s.size + pre.taken.length := hs2Size
          have hMidRun : guardMidLoop.Runs s3 s4 ((mid.taken.length + 1) * (guardStepClock + 2) + 6)
              (s.size + pre.taken.length) := by
            have hs := Routine.seq_runs gNil hMidInit.1 hMidBody
            have hsz3' : s3'.size = s.size + pre.taken.length := hs2Size
            refine hs.mono ?_ (by rw [hs3Size, hsz3', max_self])
            change _ + 1 + ((mid.taken.length + 1) * (guardStepClock + 2) + 1) ≤ _
            rw [hMidInitCost]
            omega
          -- Step 5: conditional appendGuardCell
          have hs4Size : s4.size = s.size + pre.taken.length := by
            rw [hinv4.size_eq, inv.size_eq, List.length_append, hPreAddrsLen]
            omega
          have hs4Hit' : s4.reg gHitFlag = if (false || !mid.taken.isEmpty) then .scalar 1 else .scalar 0 := hs4Hit
          have hStep5 : ∃ s5 hitRows1 stepHAddrs,
              (Routine.branch (.equal gHitFlag gOne) appendGuardCell (Routine.skip GuardRegs 10)).Runs
                s4 s5 (appendGuardScript.cost + 3)
                (s.size + pre.taken.length + (if mid.taken.isEmpty then 0 else 1)) ∧
              GuardInv pBase frame hitRows1 freeRows1
                (hits ++ (if mid.taken.isEmpty then [] else [g]))
                (hitAddrs ++ stepHAddrs)
                (frees ++ pre.taken) (freeAddrs ++ preFAddrs)
                (g :: gs) (ga :: gas) mid.rest midRestAddrs s5 := by
            cases hme : mid.taken.isEmpty with
            | true =>
                have htestH : (Comparison.equal gHitFlag gOne).target s4 = some false := by
                  simp [Comparison.target, hs4Hit', hme, hinv4.rOne]
                have hbr := Routine.branch_runs (P := appendGuardCell) htestH (Routine.skip_runs s4)
                refine ⟨s4, hitRows, [], ?_, by simpa [hme] using hinv4⟩
                exact hbr.mono (by omega) (by simp [hs4Size])
            | false =>
                have htestH : (Comparison.equal gHitFlag gOne).target s4 = some true := by
                  simp [Comparison.target, hs4Hit', hme, hinv4.rOne]
                obtain ⟨s5, hitRows1, aNew, hAppG, hinv5, _, _, _⟩ := appendGuardCell_runs hinv4
                have hbr := Routine.branch_runs (Q := Routine.skip GuardRegs 10) htestH hAppG
                refine ⟨s5, hitRows1, [aNew], ?_, by simpa [hme] using hinv5⟩
                exact hbr.mono (by omega) (by simp [hs4Size])
          obtain ⟨s5, hitRows1, stepHAddrs, hBr5, hinv5⟩ := hStep5
          -- Step 6: advance gCurG and set gFlag := 1
          let s6 := (s5.put gCurG (Arena.front gas .nil)).put gFlag (.scalar 1)
          have hAdvExec : (scSeq [scRead gCurG 3 gCurG, scCopy gOne gFlag]).exec s5 = some s6 := by
            have hRd := scRead_exec gCurG 3 gCurG s5 hinv5.rCurG (hinv5.frameSub _ _ hgLk)
            have h1 : (s5.put gCurG (Arena.front gas .nil)).reg gOne = .scalar 1 := by
              simpa [Store.put, Function.update_of_ne (gReg_ne (by decide) : gOne ≠ gCurG)] using hinv5.rOne
            simp [scSeq, Script.exec, hRd, hg3, scCopy_exec, h1, s6]
          have hAdv := (scSeq [scRead gCurG 3 gCurG, scCopy gOne gFlag]).sound gNil hAdvExec
          have hAdvCost : (scSeq [scRead gCurG 3 gCurG, scCopy gOne gFlag]).cost = 4 := by decide
          have hinv6 := hinv5.advanceG.put_high (i := 9) (by decide) (.scalar 1)
          -- Combine body of guardOuterStep
          have hStepHLen : stepHAddrs.length = if mid.taken.isEmpty then 0 else 1 := by
            have hl1 : (hitAddrs ++ stepHAddrs).length =
                (hits ++ if mid.taken.isEmpty then [] else [g]).length := hinv5.hitCells.length_eq
            have hl2 := inv.hitCells.length_eq
            simp only [List.length_append] at hl1
            cases hme : mid.taken.isEmpty
            · simp only [hme, Bool.false_eq_true, ite_false, List.length_singleton] at hl1 ⊢
              omega
            · simp only [hme, ite_true, List.length_nil] at hl1 ⊢
              omega
          have hs5Size : s5.size = s.size + pre.taken.length + (if mid.taken.isEmpty then 0 else 1) := by
            rw [hinv5.size_eq, inv.size_eq, List.length_append, List.length_append,
              hPreAddrsLen, hStepHLen]
            omega
          have hs6Size : s6.size = s5.size := rfl
          have hBody := Routine.branch_runs (P := (scCopy gZero gFlag).code gNil) htest
            (Routine.seq_runs gNil hRdLo
              (Routine.seq_runs gNil hPreRun
                (Routine.seq_runs gNil hRdHi
                  (Routine.seq_runs gNil hMidRun
                    (Routine.seq_runs gNil hBr5 hAdv.1)))))
          -- IH on (gs, mid.rest)
          obtain ⟨t, hitRows', freeRows', tailHAddrs, tailFAddrs, freesMidTail, remPEnd, remPEndAddrs,
            hTailRun, hTailInv, hTailEq, hTailLe⟩ :=
            ih hinv6 (Function.update_self ..)
          have hloop := Routine.while_step hgo hBody hTailRun
          have hPreCost : pre.taken.length + pre.rest.length = remP.length ∧
              pre.visits = pre.taken.length + 1 :=
            MarkerGap.readWhile_cost (fun p => symLtX (.point p) g.lo) remP
          have hMidCost : mid.taken.length + mid.rest.length = pre.rest.length ∧
              mid.visits = mid.taken.length + 1 :=
            MarkerGap.readWhile_cost (fun p => symLeX (.point p) g.hi) pre.rest
          have hHitsEq : (hits ++ (if mid.taken.isEmpty then [] else [g])) ++ (symGuardScan gs mid.rest).1 =
              hits ++ (symGuardScan (g :: gs) remP).1 := by
            change _ = hits ++ (if mid.taken.isEmpty then (symGuardScan gs mid.rest).1
              else g :: (symGuardScan gs mid.rest).1)
            cases mid.taken.isEmpty <;> simp [List.append_assoc]
          have hHitLenEq : (symGuardScan (g :: gs) remP).1.length =
              (if mid.taken.isEmpty then 0 else 1) + (symGuardScan gs mid.rest).1.length := by
            change (if mid.taken.isEmpty then (symGuardScan gs mid.rest).1
              else g :: (symGuardScan gs mid.rest).1).length = _
            cases mid.taken.isEmpty <;> simp [Nat.add_comm]
          have hFreesEq : (pre.taken ++ freesMidTail) ++ remPEnd = (symGuardScan (g :: gs) remP).2 := by
            rw [List.append_assoc, hTailEq]
            rfl
          have hInvFinal : GuardInv pBase frame hitRows' freeRows'
              (hits ++ (symGuardScan (g :: gs) remP).1) (hitAddrs ++ (stepHAddrs ++ tailHAddrs))
              (frees ++ (pre.taken ++ freesMidTail)) (freeAddrs ++ (preFAddrs ++ tailFAddrs))
              [] [] remPEnd remPEndAddrs t := by
            rw [← hHitsEq, ← List.append_assoc hitAddrs, ← List.append_assoc frees,
              ← List.append_assoc freeAddrs]
            exact hTailInv
          refine ⟨t, hitRows', freeRows', stepHAddrs ++ tailHAddrs, preFAddrs ++ tailFAddrs,
            pre.taken ++ freesMidTail, remPEnd, remPEndAddrs, ?_, hInvFinal, hFreesEq, by omega⟩
          have hRdLoCost : (scRead gCurG 1 gTargetX).cost = 1 := rfl
          have hRdHiCost : (scRead gCurG 2 gTargetX).cost = 1 := rfl
          have hs6Size' : ((s5.put gCurG (Arena.front gas .nil)).put gFlag (.scalar 1)).size =
              s.size + pre.taken.length + (if mid.taken.isEmpty then 0 else 1) := hs5Size
          refine hloop.mono ?_ ?_
          · have h1 : pre.taken.length + mid.taken.length + (mid.rest.length - remPEnd.length) =
                remP.length - remPEnd.length := by omega
            rw [hAdvCost, hRdLoCost, hRdHiCost]
            have hmul : (pre.taken.length + 1) * (guardStepClock + 2) +
                (mid.taken.length + 1) * (guardStepClock + 2) +
                (3 * gs.length + (mid.rest.length - remPEnd.length) + 1) * (guardStepClock + 10) +
                appendGuardScript.cost + 35 ≤
                (3 * (gs.length + 1) + (remP.length - remPEnd.length) + 1) * (guardStepClock + 10) + 1 := by
              have hle1 : (pre.taken.length + 1) * (guardStepClock + 2) ≤
                  (pre.taken.length + 1) * (guardStepClock + 10) :=
                Nat.mul_le_mul_left _ (by omega)
              have hle2 : (mid.taken.length + 1) * (guardStepClock + 2) ≤
                  (mid.taken.length + 1) * (guardStepClock + 10) :=
                Nat.mul_le_mul_left _ (by omega)
              have hdist : (pre.taken.length + 1) * (guardStepClock + 10) +
                  (mid.taken.length + 1) * (guardStepClock + 10) +
                  (3 * gs.length + (mid.rest.length - remPEnd.length) + 1) * (guardStepClock + 10) +
                  1 * (guardStepClock + 10) =
                  (3 * (gs.length + 1) + (remP.length - remPEnd.length) + 1) * (guardStepClock + 10) := by
                have hsum : (pre.taken.length + 1) + (mid.taken.length + 1) +
                    (3 * gs.length + (mid.rest.length - remPEnd.length) + 1) + 1 =
                    3 * (gs.length + 1) + (remP.length - remPEnd.length) + 1 := by omega
                rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, hsum]
              have h3 : appendGuardScript.cost + 35 ≤ 1 * (guardStepClock + 10) + 1 := by
                unfold guardStepClock; omega
              omega
            simp only [List.length_cons]
            omega
          · simp only [hs2Size, hs5Size, hs6Size', hHitLenEq, List.length_append]
            omega

theorem guardScanRoutine_runs
    (pBase frame : HeapFrame.Rows 10)
    (G : List SymCutGuard) (gAddrs : List ℕ)
    (P : List TaggedPoint) (pAddrs : List ℕ)
    (s : Store GuardRegs 10)
    (hHeap : s.heap = frame)
    (hpBase : HeapSub pBase frame)
    (hG : GuardCells pBase frame G gAddrs)
    (hP : PtCells pBase frame P pAddrs)
    (hrG : s.reg gCurG = Arena.front gAddrs .nil)
    (hrP : s.reg gCurP = Arena.front pAddrs .nil) :
    ∃ t hitRows freeRows hitAddrs freeAddrs,
      guardScanRoutine.Runs s t
        ((G.length + P.length + 1) * guardScanUnitClock)
        (s.size + G.length + P.length) ∧
      t.heap = hitRows ∪ freeRows ∪ frame ∧
      hitRows.Disjoint freeRows ∧ hitRows.Disjoint frame ∧ freeRows.Disjoint frame ∧
      GuardCells pBase hitRows (symGuardScan G P).1 hitAddrs ∧
      hitRows.keys = hitAddrs.toFinset ∧ hitAddrs.Nodup ∧
      hitRows.keys.card = (symGuardScan G P).1.length ∧
      hitRows.keys.card ≤ G.length ∧
      PtCells pBase freeRows (symGuardScan G P).2 freeAddrs ∧
      freeRows.keys = freeAddrs.toFinset ∧ freeAddrs.Nodup ∧
      freeRows.keys.card = (symGuardScan G P).2.length ∧
      freeRows.keys.card ≤ P.length ∧
      t.reg gHitHead = Arena.front hitAddrs .nil ∧
      t.reg gFreeHead = Arena.front freeAddrs .nil ∧
      SymGuardList t.heap (t.reg gHitHead) (symGuardScan G P).1 hitAddrs ∧
      SymPtList t.heap (t.reg gFreeHead) (symGuardScan G P).2 freeAddrs := by
  let s1 := (((((((s.put gNil .nil).put gZero (.scalar 0)).put gOne (.scalar 1)).put
    gHitHead .nil).put gHitTail .nil).put gFreeHead .nil).put gFreeTail .nil).put gFlag (.scalar 1)
  have hInitExec : guardInitScript.exec s = some s1 := by
    have hOne7 : (((((((s.put gNil .nil).put gZero (.scalar 0)).put gOne (.scalar 1)).put
        gHitHead .nil).put gHitTail .nil).put gFreeHead .nil).put gFreeTail .nil).reg gOne = .scalar 1 := by
      simp [Store.put]
    simp [guardInitScript, scSeq, Script.exec, scClear_exec, scConst_exec, scCopy_exec, hOne7, s1]
  have hInit := guardInitScript.sound gNil hInitExec
  have hInitCost : guardInitScript.cost = 16 := by decide
  have hinv1 : GuardInv pBase frame ∅ ∅ [] [] [] [] G gAddrs P pAddrs s1 := by
    refine ⟨?_, heap_disjoint_empty_left _, heap_disjoint_empty_left _, heap_disjoint_empty_left _,
      hpBase, trivial, by simp, List.nodup_nil, trivial, by simp, List.nodup_nil, hG, hP,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s.heap = ∅ ∪ ∅ ∪ frame
      rw [hHeap, heap_empty_union, heap_empty_union]
    · simpa [s1, Store.put] using hrG
    · simpa [s1, Store.put] using hrP
    · simp [s1, Store.put]
    · simp [s1, Store.put, Arena.back]
    · simp [s1, Store.put]
    · simp [s1, Store.put, Arena.back]
    · simp [s1, Store.put]
    · simp [s1, Store.put]
    · simp [s1, Store.put]
  have hs1Flag : s1.reg gFlag = .scalar 1 := Function.update_self ..
  obtain ⟨s2, hitRows, freeRowsMid, hitAddrs, freeAddrsMid, freesMid, remPEnd, remPEndAddrs,
    hOuterRun, hinv2, hFreesEq, hRemLe⟩ := guardOuterLoop_runs hinv1 hs1Flag
  simp only [List.nil_append] at hinv2
  obtain ⟨t, freeRows, tailFAddrs, hTailRun, hinv3⟩ := guardTailLoop_runs hinv2
  rw [hFreesEq] at hinv3
  have hWhole := Routine.seq_runs gNil hInit.1 (Routine.seq_runs gNil hOuterRun hTailRun)
  have hs1sz : s1.size = s.size := rfl
  have hHitLen : hitAddrs.length = (symGuardScan G P).1.length := hinv3.hitCells.length_eq
  have hHitLe : (symGuardScan G P).1.length ≤ G.length := symGuardScan_hit_length_le G P
  have hFreeLen : (freeAddrsMid ++ tailFAddrs).length = (symGuardScan G P).2.length :=
    hinv3.freeCells.length_eq
  have hFreeLe : (symGuardScan G P).2.length ≤ P.length := symGuardScan_free_length_le G P
  have hMidFreeLen : freeAddrsMid.length = freesMid.length := hinv2.freeCells.length_eq
  have hFreesSum : freesMid.length + remPEnd.length = (symGuardScan G P).2.length := by
    rw [← List.length_append, hFreesEq]
  have hs2sz : s2.size = s.size + (symGuardScan G P).1.length + freesMid.length := by
    rw [hinv2.size_eq, hHitLen, hMidFreeLen, Store.size, hHeap]
    omega
  have hHitCard : hitRows.keys.card = (symGuardScan G P).1.length := by
    rw [hinv3.hitKeys, List.toFinset_card_of_nodup hinv3.hitNodup, hHitLen]
  have hFreeCard : freeRows.keys.card = (symGuardScan G P).2.length := by
    rw [hinv3.freeKeys, List.toFinset_card_of_nodup hinv3.freeNodup, hFreeLen]
  have hpBaseT : HeapSub pBase t.heap := hpBase.trans hinv3.frameSub
  have hSymHit : SymGuardList t.heap (t.reg gHitHead) (symGuardScan G P).1 hitAddrs :=
    ⟨hinv3.rHitHead, hinv3.hitCells.mono hpBaseT hinv3.hitSub⟩
  have hSymFree : SymPtList t.heap (t.reg gFreeHead) (symGuardScan G P).2 (freeAddrsMid ++ tailFAddrs) :=
    ⟨hinv3.rFreeHead, hinv3.freeCells.mono hpBaseT hinv3.freeSub⟩
  refine ⟨t, hitRows, freeRows, hitAddrs, freeAddrsMid ++ tailFAddrs, ?_,
    hinv3.heap, hinv3.disjHF, hinv3.disjHFr, hinv3.disjFFr,
    hinv3.hitCells, hinv3.hitKeys, hinv3.hitNodup, hHitCard, hHitCard ▸ hHitLe,
    hinv3.freeCells, hinv3.freeKeys, hinv3.freeNodup, hFreeCard, hFreeCard ▸ hFreeLe,
    hinv3.rHitHead, hinv3.rFreeHead, hSymHit, hSymFree⟩
  refine hWhole.mono ?_ ?_
  · rw [hInitCost]
    have h1 : (remPEnd.length + 1) * (guardStepClock + 2) ≤
        (remPEnd.length + 1) * (guardStepClock + 10) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (3 * G.length + (P.length - remPEnd.length) + 1) * (guardStepClock + 10) +
        (remPEnd.length + 1) * (guardStepClock + 10) =
        (3 * G.length + P.length + 2) * (guardStepClock + 10) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have h3 : (3 * G.length + P.length + 2) * (guardStepClock + 10) ≤
        (3 * (G.length + P.length + 1)) * (guardStepClock + 10) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 3 * (G.length + P.length + 1) * (guardStepClock + 10) =
        (G.length + P.length + 1) * (3 * (guardStepClock + 10)) := by ring
    have h5 : (G.length + P.length + 1) * (3 * (guardStepClock + 10)) + 24 ≤
        (G.length + P.length + 1) * guardScanUnitClock := by
      have h6 : 3 * (guardStepClock + 10) + 24 ≤ guardScanUnitClock := by
        unfold guardScanUnitClock; omega
      have h7 : 1 * 24 ≤ (G.length + P.length + 1) * 24 := Nat.mul_le_mul_right 24 (by omega)
      have h8 : (G.length + P.length + 1) * (3 * (guardStepClock + 10)) +
          (G.length + P.length + 1) * 24 ≤ (G.length + P.length + 1) * guardScanUnitClock := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ h6
      omega
    omega
  · simp only [hs1sz, hs2sz]
    omega

/-! ### Part B.3: `gapScanRoutine` (Pass 3) and `gapScanRoutine_runs` -/

abbrev GapRegs : ℕ := symCmpXRegs + 16

abbrev pReg (i : Fin 16) : Fin GapRegs := Fin.natAdd symCmpXRegs i
abbrev pCmpLeft : Fin GapRegs := Fin.castAdd 16 regLeft
abbrev pCmpRight : Fin GapRegs := Fin.castAdd 16 regRight
abbrev pCmpOut : Fin GapRegs := Fin.castAdd 16 regOut

abbrev pCurGap : Fin GapRegs := pReg 0
abbrev pCurV : Fin GapRegs := pReg 1
abbrev pOutHead : Fin GapRegs := pReg 2
abbrev pOutTail : Fin GapRegs := pReg 3
abbrev pNil : Fin GapRegs := pReg 4
abbrev pZero : Fin GapRegs := pReg 5
abbrev pOne : Fin GapRegs := pReg 6
abbrev pTwo : Fin GapRegs := pReg 7
abbrev pFlag : Fin GapRegs := pReg 8
abbrev pCount : Fin GapRegs := pReg 9
abbrev pFirstCell : Fin GapRegs := pReg 10
abbrev pLastCell : Fin GapRegs := pReg 11
abbrev pTargetX : Fin GapRegs := pReg 12
abbrev pNew : Fin GapRegs := pReg 13
abbrev pTmp0 : Fin GapRegs := pReg 14
abbrev pTmp1 : Fin GapRegs := pReg 15

def appendShortcutScript : Script GapRegs 10 :=
  scSeq [
    scRead pFirstCell 1 pTmp0,
    scRead pLastCell 1 pTmp1,
    scWrite pNew 0 pTmp0,
    scWrite pNew 1 pTmp1,
    scWrite pNew 2 pNil,
    .branch (.equal pOutHead pNil)
      (scSeq [scCopy pNew pOutHead, scCopy pNew pOutTail])
      (scSeq [scWrite pOutTail 2 pNew, scCopy pNew pOutTail])
  ]

def appendShortcutCell : Routine GapRegs 10 :=
  Routine.seq pNil (DCH.Unified.Barrier.allocReg pNew) (appendShortcutScript.code pNil)

def gapPreStep : Routine GapRegs 10 :=
  Routine.branch (.equal pCurV pNil)
    ((scCopy pZero pFlag).code pNil)
    (Routine.seq pNil ((scSeq [scCopy pCurV pCmpLeft, scCopy pTargetX pCmpRight]).code pNil)
      (Routine.seq pNil (symCmpXRoutine.bank 16)
        (Routine.branch (.less pZero pCmpOut)
          ((scCopy pZero pFlag).code pNil)
          ((scRead pCurV 2 pCurV).code pNil))))

def gapPreLoop : Routine GapRegs 10 :=
  Routine.seq pNil ((scCopy pOne pFlag).code pNil)
    (Routine.repeatWhile (.equal pFlag pOne) pNil gapPreStep)

def gapRunTakeScript : Script GapRegs 10 :=
  scSeq [
    .branch (.equal pCount pZero) (scCopy pCurV pFirstCell) .skip,
    scCopy pCurV pLastCell,
    scAdd pCount pOne pCount,
    scRead pCurV 2 pCurV
  ]

def gapRunStep : Routine GapRegs 10 :=
  Routine.branch (.equal pCurV pNil)
    ((scCopy pZero pFlag).code pNil)
    (Routine.seq pNil ((scSeq [scCopy pCurV pCmpLeft, scCopy pTargetX pCmpRight]).code pNil)
      (Routine.seq pNil (symCmpXRoutine.bank 16)
        (Routine.branch (.less pCmpOut pZero)
          (gapRunTakeScript.code pNil)
          ((scCopy pZero pFlag).code pNil))))

def gapRunLoop : Routine GapRegs 10 :=
  Routine.seq pNil ((scSeq [scCopy pZero pCount, scCopy pOne pFlag]).code pNil)
    (Routine.repeatWhile (.equal pFlag pOne) pNil gapRunStep)

def gapEmitShortcut : Routine GapRegs 10 :=
  Routine.branch (.less pTwo pCount)
    (Routine.seq pNil ((scSeq [scCopy pFirstCell pCmpLeft, scCopy pLastCell pCmpRight]).code pNil)
      (Routine.seq pNil (symCmpXRoutine.bank 16)
        (Routine.branch (.less pCmpOut pZero)
          appendShortcutCell
          (Routine.skip GapRegs 10))))
    (Routine.skip GapRegs 10)

def gapOuterStep : Routine GapRegs 10 :=
  Routine.branch (.equal pCurGap pNil)
    ((scCopy pZero pFlag).code pNil)
    (Routine.seq pNil ((scRead pCurGap 0 pTargetX).code pNil)
      (Routine.seq pNil gapPreLoop
        (Routine.seq pNil ((scRead pCurGap 1 pTargetX).code pNil)
          (Routine.seq pNil gapRunLoop
            (Routine.seq pNil gapEmitShortcut
              ((scSeq [scRead pCurGap 2 pCurGap, scCopy pOne pFlag]).code pNil))))))

def gapInitScript : Script GapRegs 10 :=
  scSeq [
    scClear pNil,
    scConst 0 pZero,
    scConst 1 pOne,
    scConst 2 pTwo,
    scClear pOutHead,
    scClear pOutTail,
    scCopy pOne pFlag
  ]

/-- Physical Pass 3 marker-gap scan routine over `symCmpXRoutine`. -/
def gapScanRoutine : Routine GapRegs 10 :=
  Routine.seq pNil (gapInitScript.code pNil)
    (Routine.repeatWhile (.equal pFlag pOne) pNil gapOuterStep)

def gapStepClock : ℕ :=
  symCmpXClock + appendShortcutScript.cost + gapRunTakeScript.cost + 40

def gapScanUnitClock : ℕ :=
  5 * (gapStepClock + 10) + 50

private structure GapInv (pBase frame scRows : HeapFrame.Rows 10)
    (scs : List SymShortcut) (scAddrs : List ℕ)
    (remG : List SymGap) (remGAddrs : List ℕ)
    (remV : List TaggedPoint) (remVAddrs : List ℕ)
    (s : Store GapRegs 10) : Prop where
  heap : s.heap = scRows ∪ frame
  disj : scRows.Disjoint frame
  pBaseSub : HeapSub pBase frame
  scCells : ShortcutCells pBase scRows scs scAddrs
  scKeys : scRows.keys = scAddrs.toFinset
  scNodup : scAddrs.Nodup
  remGCells : GapCells pBase frame remG remGAddrs
  remVCells : PtCells pBase frame remV remVAddrs
  rCurGap : s.reg pCurGap = Arena.front remGAddrs .nil
  rCurV : s.reg pCurV = Arena.front remVAddrs .nil
  rOutHead : s.reg pOutHead = Arena.front scAddrs .nil
  rOutTail : s.reg pOutTail = Arena.back scAddrs .nil
  rNil : s.reg pNil = .nil
  rZero : s.reg pZero = .scalar 0
  rOne : s.reg pOne = .scalar 1
  rTwo : s.reg pTwo = .scalar 2

private theorem GapInv.frameSub {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s) :
    HeapSub frame s.heap := by
  rw [inv.heap]
  exact heapSub_union_right inv.disj

private theorem GapInv.scSub {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s) :
    HeapSub scRows s.heap := by
  rw [inv.heap]
  exact heapSub_union_left _ _

private theorem GapInv.size_eq {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s) :
    s.size = scAddrs.length + frame.keys.card := by
  rw [Store.size, inv.heap, heap_union_card inv.disj, inv.scKeys,
    List.toFinset_card_of_nodup inv.scNodup]

private theorem pReg_ne {i j : Fin 16} (h : i ≠ j) : pReg i ≠ pReg j :=
  regNatAdd_ne_of_ne h

private theorem GapInv.put_high {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s)
    {i : Fin 16} (hi : 8 ≤ i.val) (w : Word) :
    GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs (s.put (pReg i) w) := by
  have hne : ∀ j : Fin 16, j.val < 8 → pReg j ≠ pReg i := fun j hj =>
    pReg_ne (fun heq => by have := congrArg Fin.val heq; omega)
  exact ⟨inv.heap, inv.disj, inv.pBaseSub, inv.scCells, inv.scKeys, inv.scNodup,
    inv.remGCells, inv.remVCells,
    (Function.update_of_ne (hne 0 (by decide)) ..).trans inv.rCurGap,
    (Function.update_of_ne (hne 1 (by decide)) ..).trans inv.rCurV,
    (Function.update_of_ne (hne 2 (by decide)) ..).trans inv.rOutHead,
    (Function.update_of_ne (hne 3 (by decide)) ..).trans inv.rOutTail,
    (Function.update_of_ne (hne 4 (by decide)) ..).trans inv.rNil,
    (Function.update_of_ne (hne 5 (by decide)) ..).trans inv.rZero,
    (Function.update_of_ne (hne 6 (by decide)) ..).trans inv.rOne,
    (Function.update_of_ne (hne 7 (by decide)) ..).trans inv.rTwo⟩

private theorem GapInv.advanceV {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs : List ℕ}
    {remG : List SymGap} {v : TaggedPoint} {vs : List TaggedPoint}
    {va : ℕ} {vas : List ℕ} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs (v :: vs) (va :: vas) s) :
    GapInv pBase frame scRows scs scAddrs remG remGAddrs vs vas
      (s.put pCurV (Arena.front vas .nil)) := by
  exact ⟨inv.heap, inv.disj, inv.pBaseSub, inv.scCells, inv.scKeys, inv.scNodup,
    inv.remGCells, inv.remVCells.2,
    (Function.update_of_ne (pReg_ne (by decide) : pCurGap ≠ pCurV) ..).trans inv.rCurGap,
    Function.update_self ..,
    (Function.update_of_ne (pReg_ne (by decide) : pOutHead ≠ pCurV) ..).trans inv.rOutHead,
    (Function.update_of_ne (pReg_ne (by decide) : pOutTail ≠ pCurV) ..).trans inv.rOutTail,
    (Function.update_of_ne (pReg_ne (by decide) : pNil ≠ pCurV) ..).trans inv.rNil,
    (Function.update_of_ne (pReg_ne (by decide) : pZero ≠ pCurV) ..).trans inv.rZero,
    (Function.update_of_ne (pReg_ne (by decide) : pOne ≠ pCurV) ..).trans inv.rOne,
    (Function.update_of_ne (pReg_ne (by decide) : pTwo ≠ pCurV) ..).trans inv.rTwo⟩

private theorem GapInv.advanceGap {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remVAddrs : List ℕ}
    {g : SymGap} {gs : List SymGap} {ga : ℕ} {gas : List ℕ}
    {remV : List TaggedPoint} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs (g :: gs) (ga :: gas) remV remVAddrs s) :
    GapInv pBase frame scRows scs scAddrs gs gas remV remVAddrs
      (s.put pCurGap (Arena.front gas .nil)) := by
  exact ⟨inv.heap, inv.disj, inv.pBaseSub, inv.scCells, inv.scKeys, inv.scNodup,
    inv.remGCells.2, inv.remVCells,
    Function.update_self ..,
    (Function.update_of_ne (pReg_ne (by decide) : pCurV ≠ pCurGap) ..).trans inv.rCurV,
    (Function.update_of_ne (pReg_ne (by decide) : pOutHead ≠ pCurGap) ..).trans inv.rOutHead,
    (Function.update_of_ne (pReg_ne (by decide) : pOutTail ≠ pCurGap) ..).trans inv.rOutTail,
    (Function.update_of_ne (pReg_ne (by decide) : pNil ≠ pCurGap) ..).trans inv.rNil,
    (Function.update_of_ne (pReg_ne (by decide) : pZero ≠ pCurGap) ..).trans inv.rZero,
    (Function.update_of_ne (pReg_ne (by decide) : pOne ≠ pCurGap) ..).trans inv.rOne,
    (Function.update_of_ne (pReg_ne (by decide) : pTwo ≠ pCurGap) ..).trans inv.rTwo⟩

private theorem appendShortcutCell_runs {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint}
    {firstAddr lastAddr lPtAddr rPtAddr : ℕ} {rowL rowR : Fin 10 → Word}
    {leftPt rightPt : TaggedPoint} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s)
    (hFirst : s.reg pFirstCell = .ptr firstAddr)
    (hLast : s.reg pLastCell = .ptr lastAddr)
    (hRowL : frame.lookup firstAddr = some rowL) (hL1 : rowL 1 = .ptr lPtAddr)
    (hPtL : TaggedPointRow pBase lPtAddr leftPt)
    (hRowR : frame.lookup lastAddr = some rowR) (hR1 : rowR 1 = .ptr rPtAddr)
    (hPtR : TaggedPointRow pBase rPtAddr rightPt) :
    ∃ t scRows' aNew,
      appendShortcutCell.Runs s t (appendShortcutScript.cost + 2) (s.size + 1) ∧
      GapInv pBase frame scRows' (scs ++ [⟨leftPt, rightPt⟩]) (scAddrs ++ [aNew])
        remG remGAddrs remV remVAddrs t := by
  let aNew := s.heap.keys.sup Nat.succ
  have hfreshS : aNew ∉ s.heap.keys := fun hi =>
    Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have hfreshSc : aNew ∉ scRows := fun h => hfreshS (by
    rw [inv.heap, Finmap.keys_union]
    exact Finset.mem_union_left _ (Finmap.mem_keys.mpr h))
  have hfreshFr : aNew ∉ frame := fun h => hfreshS (by
    rw [inv.heap, Finmap.keys_union]
    exact Finset.mem_union_right _ (Finmap.mem_keys.mpr h))
  have hfreshAddrs : aNew ∉ scAddrs := fun h => hfreshSc (by
    rw [← Finmap.mem_keys, inv.scKeys]; exact List.mem_toFinset.mpr h)
  let s1 : Store GapRegs 10 :=
    ⟨Function.update s.reg pNew (.ptr aNew), s.heap.insert aNew (fun _ => .nil)⟩
  have hAlloc : (DCH.Unified.Barrier.allocReg pNew).Runs s s1 1 (s.size + 1) :=
    DCH.Unified.Barrier.allocReg_runs s pNew
  have hSize1 : s1.size = s.size + 1 := by
    change (s.heap.insert aNew _).keys.card = s.heap.keys.card + 1
    rw [heap_keys_insert, Finset.card_insert_of_notMem hfreshS]
  have hFirstNeNew : firstAddr ≠ aNew := fun h => hfreshFr (h ▸ Finmap.mem_of_lookup_eq_some hRowL)
  have hLastNeNew : lastAddr ≠ aNew := fun h => hfreshFr (h ▸ Finmap.mem_of_lookup_eq_some hRowR)
  have hLkL1 : s1.heap.lookup firstAddr = some rowL := by
    change (s.heap.insert aNew _).lookup firstAddr = some rowL
    rw [Finmap.lookup_insert_of_ne _ hFirstNeNew]
    exact inv.frameSub _ _ hRowL
  have hLkR1 : s1.heap.lookup lastAddr = some rowR := by
    change (s.heap.insert aNew _).lookup lastAddr = some rowR
    rw [Finmap.lookup_insert_of_ne _ hLastNeNew]
    exact inv.frameSub _ _ hRowR
  let s2 := s1.put pTmp0 (.ptr lPtAddr)
  let s3 := s2.put pTmp1 (.ptr rPtAddr)
  let r0 : Fin 10 → Word := Function.update (fun _ => .nil) 0 (.ptr lPtAddr)
  let r1 : Fin 10 → Word := Function.update r0 1 (.ptr rPtAddr)
  let rowNew : Fin 10 → Word := Function.update r1 2 .nil
  have hrow0 : rowNew 0 = .ptr lPtAddr := by simp [rowNew, r1, r0]
  have hrow1 : rowNew 1 = .ptr rPtAddr := by simp [rowNew, r1]
  have hrow2 : rowNew 2 = .nil := by simp [rowNew]
  let s4 : Store GapRegs 10 := { s3 with heap := s3.heap.insert aNew r0 }
  let s5 : Store GapRegs 10 := { s4 with heap := s4.heap.insert aNew r1 }
  let s6 : Store GapRegs 10 := { s5 with heap := s5.heap.insert aNew rowNew }
  have hs6Heap : s6.heap = s.heap.insert aNew rowNew := by
    change (((s.heap.insert aNew _).insert aNew r0).insert aNew r1).insert aNew rowNew = _
    rw [heap_insert_insert, heap_insert_insert, heap_insert_insert]
  have hs1First : s1.reg pFirstCell = .ptr firstAddr := by
    simpa [s1, Function.update_of_ne (pReg_ne (by decide) : pFirstCell ≠ pNew)] using hFirst
  have hs2Last : s2.reg pLastCell = .ptr lastAddr := by
    simpa [s2, s1, Store.put] using hLast
  have hs3New : s3.reg pNew = .ptr aNew := by simp [s3, s2, s1, Store.put]
  have hs3T0 : s3.reg pTmp0 = .ptr lPtAddr := by simp [s3, s2, Store.put]
  have hs3T1 : s3.reg pTmp1 = .ptr rPtAddr := by simp [s3, Store.put]
  have hs6Pres : ∀ r : Fin GapRegs, r ≠ pNew → r ≠ pTmp0 → r ≠ pTmp1 → s6.reg r = s.reg r := by
    intro r h1 h2 h3
    change Function.update (Function.update (Function.update s.reg pNew (.ptr aNew))
      pTmp0 (.ptr lPtAddr)) pTmp1 (.ptr rPtAddr) r = s.reg r
    rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have hs4New : s4.reg pNew = .ptr aNew := hs3New
  have hs5New : s5.reg pNew = .ptr aNew := hs3New
  have hs6New : s6.reg pNew = .ptr aNew := hs3New
  have hs4T1 : s4.reg pTmp1 = .ptr rPtAddr := hs3T1
  have hs5Nil : s5.reg pNil = .nil :=
    (hs6Pres pNil (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))).trans inv.rNil
  have hs6Nil : s6.reg pNil = .nil := hs5Nil
  have he1 : (scRead pFirstCell 1 pTmp0).exec s1 = some s2 := by
    simpa [s2, hL1] using scRead_exec pFirstCell 1 pTmp0 s1 hs1First hLkL1
  have he2 : (scRead pLastCell 1 pTmp1).exec s2 = some s3 := by
    simpa [s3, hR1] using scRead_exec pLastCell 1 pTmp1 s2 hs2Last hLkR1
  have he3 : (scWrite pNew 0 pTmp0).exec s3 = some s4 := by
    simpa [s4, r0, hs3T0] using scWrite_exec pNew 0 pTmp0 s3 hs3New (Finmap.lookup_insert _)
  have he4 : (scWrite pNew 1 pTmp1).exec s4 = some s5 := by
    simpa [s5, r1, hs4T1] using scWrite_exec pNew 1 pTmp1 s4 hs4New (Finmap.lookup_insert _)
  have he5 : (scWrite pNew 2 pNil).exec s5 = some s6 := by
    simpa [s6, rowNew, hs5Nil] using scWrite_exec pNew 2 pNil s5 hs5New (Finmap.lookup_insert _)
  have hs6OH : s6.reg pOutHead = Arena.front scAddrs .nil :=
    (hs6Pres pOutHead (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))).trans inv.rOutHead
  have hs6OT : s6.reg pOutTail = Arena.back scAddrs .nil :=
    (hs6Pres pOutTail (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))).trans inv.rOutTail
  have hHeap6 : s6.heap = scRows.insert aNew rowNew ∪ frame := by
    rw [hs6Heap, inv.heap, heap_insert_union_left]
  have hDisj6 : (scRows.insert aNew rowNew).Disjoint frame :=
    heap_insert_disjoint inv.disj hfreshFr _
  cases scAddrs with
  | nil =>
      cases scs with
      | cons _ _ => exact False.elim inv.scCells
      | nil =>
          let t := (s6.put pOutHead (.ptr aNew)).put pOutTail (.ptr aNew)
          have hbr : (Script.branch (.equal pOutHead pNil)
              (scSeq [scCopy pNew pOutHead, scCopy pNew pOutTail])
              (scSeq [scWrite pOutTail 2 pNew, scCopy pNew pOutTail])).exec s6 = some t := by
            have htest : (Comparison.equal pOutHead pNil).target s6 = some true := by
              simp [Comparison.target, hs6OH, hs6Nil]
            simp [Script.exec, htest, scSeq, scCopy_exec, hs6New, t, Store.put]
          have hExec : appendShortcutScript.exec s1 = some t :=
            scSeq_cons_exec _ _ he1 (scSeq_cons_exec _ _ he2
              (scSeq_cons_exec _ _ he3 (scSeq_cons_exec _ _ he4
                (scSeq_cons_exec _ _ he5 (scSeq_cons_exec _ _ hbr rfl)))))
          have hSc := appendShortcutScript.sound pNil hExec
          have hSeq := Routine.seq_runs pNil hAlloc hSc.1
          rw [hSize1, max_self] at hSeq
          have hKeysEmpty : scRows.keys = ∅ := by simpa using inv.scKeys
          obtain ⟨hCells', hKeys', hNd'⟩ :=
            ShortcutCells.snoc_nil (sc := ⟨leftPt, rightPt⟩) hKeysEmpty hPtL hPtR hrow0 hrow1 hrow2
          have htPres : ∀ r : Fin GapRegs, r ≠ pNew → r ≠ pTmp0 → r ≠ pTmp1 →
              r ≠ pOutHead → r ≠ pOutTail → t.reg r = s.reg r := by
            intro r h1 h2 h3 h4 h5
            change Function.update (Function.update s6.reg pOutHead (.ptr aNew))
              pOutTail (.ptr aNew) r = s.reg r
            rw [Function.update_of_ne h5, Function.update_of_ne h4]
            exact hs6Pres r h1 h2 h3
          refine ⟨t, scRows.insert aNew rowNew, aNew, hSeq.mono (by omega) le_rfl, ?_⟩
          refine ⟨hHeap6, hDisj6, inv.pBaseSub, hCells', hKeys', hNd',
            inv.remGCells, inv.remVCells, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [htPres pCurGap (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
              (pReg_ne (by decide)) (pReg_ne (by decide))]
            exact inv.rCurGap
          · rw [htPres pCurV (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
              (pReg_ne (by decide)) (pReg_ne (by decide))]
            exact inv.rCurV
          · simp [t, Store.put]
          · simp [t, Store.put, Arena.back]
          · rw [htPres pNil (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
              (pReg_ne (by decide)) (pReg_ne (by decide))]
            exact inv.rNil
          · rw [htPres pZero (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
              (pReg_ne (by decide)) (pReg_ne (by decide))]
            exact inv.rZero
          · rw [htPres pOne (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
              (pReg_ne (by decide)) (pReg_ne (by decide))]
            exact inv.rOne
          · rw [htPres pTwo (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
              (pReg_ne (by decide)) (pReg_ne (by decide))]
            exact inv.rTwo
  | cons sb sbs =>
      have hne : sb :: sbs ≠ [] := by simp
      obtain ⟨last, lastRow, hback, hlastMem, hlastLk⟩ := inv.scCells.last_row hne
      have hlastNeNew : last ≠ aNew := fun h => hfreshAddrs (h ▸ hlastMem)
      have hlastNotFr : last ∉ frame := fun h =>
        inv.disj last (Finmap.mem_of_lookup_eq_some hlastLk) h
      have hlastLkS6 : s6.heap.lookup last = some lastRow := by
        rw [hs6Heap, Finmap.lookup_insert_of_ne _ hlastNeNew]
        exact inv.scSub _ _ hlastLk
      let s7 : Store GapRegs 10 :=
        { s6 with heap := s6.heap.insert last (Function.update lastRow 2 (.ptr aNew)) }
      let t : Store GapRegs 10 := s7.put pOutTail (.ptr aNew)
      have hbr : (Script.branch (.equal pOutHead pNil)
          (scSeq [scCopy pNew pOutHead, scCopy pNew pOutTail])
          (scSeq [scWrite pOutTail 2 pNew, scCopy pNew pOutTail])).exec s6 = some t := by
        have htest : (Comparison.equal pOutHead pNil).target s6 = some false := by
          simp [Comparison.target, hs6OH, hs6Nil]
        have hw : (scWrite pOutTail 2 pNew).exec s6 = some s7 := by
          simpa [s7, hs6New] using scWrite_exec pOutTail 2 pNew s6 (hs6OT.trans hback) hlastLkS6
        have hs7New : s7.reg pNew = .ptr aNew := hs6New
        simp [Script.exec, htest, scSeq, hw, scCopy_exec, hs7New, t]
      have hExec : appendShortcutScript.exec s1 = some t :=
        scSeq_cons_exec _ _ he1 (scSeq_cons_exec _ _ he2
          (scSeq_cons_exec _ _ he3 (scSeq_cons_exec _ _ he4
            (scSeq_cons_exec _ _ he5 (scSeq_cons_exec _ _ hbr rfl)))))
      have hSc := appendShortcutScript.sound pNil hExec
      have hSeq := Routine.seq_runs pNil hAlloc hSc.1
      rw [hSize1, max_self] at hSeq
      let scRows' := (scRows.insert aNew rowNew).insert last (Function.update lastRow 2 (.ptr aNew))
      obtain ⟨hCells', hKeys', hNd'⟩ :=
        inv.scCells.snoc_cons (sc := ⟨leftPt, rightPt⟩) hne inv.scNodup inv.scKeys hfreshAddrs
          hback hlastLk hPtL hPtR hrow0 hrow1 hrow2
      have hHeap' : t.heap = scRows' ∪ frame := by
        change s6.heap.insert last (Function.update lastRow 2 (.ptr aNew)) = _
        rw [hHeap6, heap_insert_union_left]
      have hDisj' : scRows'.Disjoint frame :=
        heap_insert_disjoint hDisj6 hlastNotFr _
      have htPres : ∀ r : Fin GapRegs, r ≠ pNew → r ≠ pTmp0 → r ≠ pTmp1 →
          r ≠ pOutTail → t.reg r = s.reg r := by
        intro r h1 h2 h3 h4
        change Function.update s6.reg pOutTail (.ptr aNew) r = s.reg r
        rw [Function.update_of_ne h4]
        exact hs6Pres r h1 h2 h3
      refine ⟨t, scRows', aNew, hSeq.mono (by omega) le_rfl, ?_⟩
      refine ⟨hHeap', hDisj', inv.pBaseSub, hCells', hKeys', hNd',
        inv.remGCells, inv.remVCells, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htPres pCurGap (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
          (pReg_ne (by decide))]
        exact inv.rCurGap
      · rw [htPres pCurV (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
          (pReg_ne (by decide))]
        exact inv.rCurV
      · rw [htPres pOutHead (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
          (pReg_ne (by decide)),
          inv.rOutHead, front_append_singleton_of_ne_nil hne]
      · simpa [t, Store.put] using (back_append_singleton (sb :: sbs) aNew).symm
      · rw [htPres pNil (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
          (pReg_ne (by decide))]
        exact inv.rNil
      · rw [htPres pZero (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
          (pReg_ne (by decide))]
        exact inv.rZero
      · rw [htPres pOne (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
          (pReg_ne (by decide))]
        exact inv.rOne
      · rw [htPres pTwo (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
          (pReg_ne (by decide))]
        exact inv.rTwo

private theorem gapPreLoop_body_runs {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint} {xAddr : ℕ} {xVal : SymX}
    {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s)
    (hflag : s.reg pFlag = .scalar 1)
    (htgt : s.reg pTargetX = .ptr xAddr)
    (hx : SymXRow pBase xAddr xVal) :
    let pre := MarkerGap.readWhile (fun p => symLeX (.point p) xVal) remV
    ∃ t remVAddrs',
      (Routine.repeatWhile (.equal pFlag pOne) pNil gapPreStep).Runs s t
        ((pre.taken.length + 1) * (gapStepClock + 2) + 1) s.size ∧
      GapInv pBase frame scRows scs scAddrs remG remGAddrs pre.rest remVAddrs' t := by
  induction remV generalizing remVAddrs s with
  | nil =>
      cases remVAddrs with
      | cons _ _ => exact False.elim inv.remVCells
      | nil =>
          have hgo : (Comparison.equal pFlag pOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal pCurV pNil).target s = some true := by
            simp [Comparison.target, inv.rCurV, inv.rNil]
          let s1 := s.put pFlag (.scalar 0)
          have hstep1 := ((scCopy pZero pFlag).sound pNil
            (by simpa [s1, inv.rZero] using scCopy_exec pZero pFlag s)).1
          have hbr : gapPreStep.Runs s s1 2 (max s.size s.size) :=
            Routine.branch_runs htest hstep1
          have hdone : (Comparison.equal pFlag pOne).target s1 = some false := by
            simp [Comparison.target, s1, Store.put, inv.rOne]
          have hloop := Routine.while_step hgo hbr
            (Routine.while_done (reg := pNil) (body := gapPreStep) hdone)
          have hinv1 := inv.put_high (i := 8) (by decide) (.scalar 0)
          refine ⟨s1, [], ?_, by simpa [MarkerGap.readWhile] using hinv1⟩
          have hs1sz : s1.size = s.size := rfl
          exact hloop.mono (by simp [MarkerGap.readWhile, gapStepClock]) (by simp [hs1sz])
  | cons v vs ih =>
      cases remVAddrs with
      | nil => exact False.elim inv.remVCells
      | cons va vas =>
          have hgo : (Comparison.equal pFlag pOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal pCurV pNil).target s = some false := by
            simp [Comparison.target, inv.rCurV, inv.rNil]
          let s1 := (s.put pCmpLeft (.ptr va)).put pCmpRight (.ptr xAddr)
          have hcpExec : (scSeq [scCopy pCurV pCmpLeft, scCopy pTargetX pCmpRight]).exec s = some s1 := by
            have hTgt1 : (s.put pCmpLeft (.ptr va)).reg pTargetX = .ptr xAddr := by
              simpa [Store.put, Function.update_of_ne (regCastAdd_ne_natAdd regLeft 12).symm] using htgt
            simp [scSeq, Script.exec, scCopy_exec, inv.rCurV, hTgt1, s1]
          have hcp := (scSeq [scCopy pCurV pCmpLeft, scCopy pTargetX pCmpRight]).sound pNil hcpExec
          have hSymL : SymXRow s1.heap va (.point v) :=
            inv.remVCells.head_symXRow (inv.pBaseSub.trans inv.frameSub) inv.frameSub
          have hSymR : SymXRow s1.heap xAddr xVal :=
            hx.mono (inv.pBaseSub.trans inv.frameSub)
          have hs1L : s1.reg pCmpLeft = .ptr va := by
            have hne : pCmpLeft ≠ pCmpRight := fun h => by
              have := congrArg Fin.val h; simp [pCmpLeft, pCmpRight, regLeft, regRight, symReg] at this
            simp [s1, Store.put, Function.update_of_ne hne]
          have hs1R : s1.reg pCmpRight = .ptr xAddr := by simp [s1, Store.put]
          obtain ⟨s2, hcmpRun, hcmpHeap, hcmpOut, hcmpKeep⟩ :=
            symCmpX_bank_runs 16 s1 hSymL hSymR hs1L hs1R
          have hs2Keep : ∀ j : Fin 16, s2.reg (pReg j) = s.reg (pReg j) := by
            intro j
            rw [hcmpKeep j]
            change Function.update (Function.update s.reg pCmpLeft (.ptr va))
              pCmpRight (.ptr xAddr) (pReg j) = s.reg (pReg j)
            rw [Function.update_of_ne (regCastAdd_ne_natAdd regRight j).symm,
              Function.update_of_ne (regCastAdd_ne_natAdd regLeft j).symm]
          have hs2Inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs (v :: vs) (va :: vas) s2 :=
            ⟨hcmpHeap.trans inv.heap, inv.disj, inv.pBaseSub, inv.scCells, inv.scKeys, inv.scNodup,
              inv.remGCells, inv.remVCells,
              (hs2Keep 0).trans inv.rCurGap, (hs2Keep 1).trans inv.rCurV,
              (hs2Keep 2).trans inv.rOutHead, (hs2Keep 3).trans inv.rOutTail,
              (hs2Keep 4).trans inv.rNil, (hs2Keep 5).trans inv.rZero,
              (hs2Keep 6).trans inv.rOne, (hs2Keep 7).trans inv.rTwo⟩
          have hs2Size : s2.size = s.size := congrArg (fun h => h.keys.card) hcmpHeap
          have hs1Size : s1.size = s.size := rfl
          have hcpCost : (scSeq [scCopy pCurV pCmpLeft, scCopy pTargetX pCmpRight]).cost = 4 := by decide
          cases hle : symLeX (.point v) xVal with
          | false =>
              have hIsGt : 0 < encode (symCmpX (.point v) xVal) := by
                rw [zero_lt_encode_iff]
                simpa [symLeX] using hle
              have hbrTest : (Comparison.less pZero pCmpOut).target s2 = some true := by
                simp [Comparison.target, pCmpOut, hcmpOut, hs2Inv.rZero, hIsGt]
              let s3 := s2.put pFlag (.scalar 0)
              have hset0 := ((scCopy pZero pFlag).sound pNil
                (by simpa [s3, hs2Inv.rZero] using scCopy_exec pZero pFlag s2)).1
              have hbr1 := Routine.branch_runs (Q := (scRead pCurV 2 pCurV).code pNil) hbrTest hset0
              have hbody := Routine.branch_runs (P := (scCopy pZero pFlag).code pNil) htest
                (Routine.seq_runs pNil hcp.1 (Routine.seq_runs pNil hcmpRun hbr1))
              have hdone : (Comparison.equal pFlag pOne).target s3 = some false := by
                simp [Comparison.target, s3, Store.put, hs2Inv.rOne]
              have hloop := Routine.while_step hgo hbody
                (Routine.while_done (reg := pNil) (body := gapPreStep) hdone)
              have hinv3 := hs2Inv.put_high (i := 8) (by decide) (.scalar 0)
              have hs3Size : (s2.put pFlag (.scalar 0)).size = s.size := hs2Size
              have hset0Cost : (scCopy pZero pFlag).cost = 1 := rfl
              refine ⟨s3, va :: vas, ?_, by simpa [MarkerGap.readWhile, hle] using hinv3⟩
              exact hloop.mono
                (by simp [MarkerGap.readWhile, hle, gapStepClock, hcpCost, hset0Cost]; omega)
                (by simp [hs1Size, hs2Size, hs3Size])
          | true =>
              have hNotGt : ¬ (0 < encode (symCmpX (.point v) xVal)) := by
                rw [zero_lt_encode_iff]
                intro hEq
                simp [symLeX, hEq] at hle
              have hbrTest : (Comparison.less pZero pCmpOut).target s2 = some false := by
                simp [Comparison.target, pCmpOut, hcmpOut, hs2Inv.rZero, hNotGt]
              rcases hs2Inv.remVCells.1 with ⟨vRow, _, hvLk, _, _, hv2, _⟩
              have hvLk2 : s2.heap.lookup va = some vRow := hs2Inv.frameSub _ _ hvLk
              let s3 := s2.put pCurV (Arena.front vas .nil)
              have hadv := ((scRead pCurV 2 pCurV).sound pNil
                (by simpa [s3, hv2] using scRead_exec pCurV 2 pCurV s2 hs2Inv.rCurV hvLk2)).1
              have hbr1 := Routine.branch_runs (P := (scCopy pZero pFlag).code pNil) hbrTest hadv
              have hbody := Routine.branch_runs (P := (scCopy pZero pFlag).code pNil) htest
                (Routine.seq_runs pNil hcp.1 (Routine.seq_runs pNil hcmpRun hbr1))
              have hinv3 := hs2Inv.advanceV
              have hs3Flag : s3.reg pFlag = .scalar 1 := by
                simpa [s3, Store.put] using (hs2Keep 8).trans hflag
              have hs3Tgt : s3.reg pTargetX = .ptr xAddr := by
                simpa [s3, Store.put] using (hs2Keep 12).trans htgt
              obtain ⟨t, remVAddrs', hTailRun, hTailInv⟩ := ih hinv3 hs3Flag hs3Tgt
              have hloop := Routine.while_step hgo hbody hTailRun
              have hs3Size : (s2.put pCurV (Arena.front vas .nil)).size = s.size := hs2Size
              have hRdCost : (scRead pCurV 2 pCurV).cost = 1 := rfl
              have hStepBound : symCmpXClock + 20 ≤ gapStepClock := by unfold gapStepClock; omega
              refine ⟨t, remVAddrs', ?_, by simpa [MarkerGap.readWhile, hle] using hTailInv⟩
              exact hloop.mono
                (by simp only [MarkerGap.readWhile, hle, ite_true, List.length_cons,
                  hcpCost, hRdCost, Nat.add_mul]; omega)
                (by simp only [hs1Size, hs2Size, hs3Size]; omega)

private def RunAcc (pBase frame : HeapFrame.Rows 10) (acc : List (TaggedPoint × ℕ))
    (s : Store GapRegs 10) : Prop :=
  s.reg pCount = .scalar (acc.length : ℝ) ∧
  (∀ x ∈ acc, ∃ row ptAddr, frame.lookup x.2 = some row ∧
    row 0 = .scalar 0 ∧ row 1 = .ptr ptAddr ∧ TaggedPointRow pBase ptAddr x.1) ∧
  (match acc with
   | [] => True
   | a :: rest =>
       s.reg pFirstCell = .ptr a.2 ∧
       s.reg pLastCell = .ptr ((a :: rest).getLast (by simp)).2)

private theorem gapRunLoop_body_runs {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint} {xAddr : ℕ} {xVal : SymX}
    {acc : List (TaggedPoint × ℕ)} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s)
    (hacc : RunAcc pBase frame acc s)
    (hflag : s.reg pFlag = .scalar 1)
    (htgt : s.reg pTargetX = .ptr xAddr)
    (hx : SymXRow pBase xAddr xVal) :
    let run := MarkerGap.readWhile (fun p => symLtX (.point p) xVal) remV
    ∃ t remVAddrs' accTail,
      (Routine.repeatWhile (.equal pFlag pOne) pNil gapRunStep).Runs s t
        ((run.taken.length + 1) * (gapStepClock + 2) + 1) s.size ∧
      GapInv pBase frame scRows scs scAddrs remG remGAddrs run.rest remVAddrs' t ∧
      RunAcc pBase frame (acc ++ accTail) t ∧
      accTail.map Prod.fst = run.taken := by
  induction remV generalizing acc remVAddrs s with
  | nil =>
      cases remVAddrs with
      | cons _ _ => exact False.elim inv.remVCells
      | nil =>
          have hgo : (Comparison.equal pFlag pOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal pCurV pNil).target s = some true := by
            simp [Comparison.target, inv.rCurV, inv.rNil]
          let s1 := s.put pFlag (.scalar 0)
          have hstep1 := ((scCopy pZero pFlag).sound pNil
            (by simpa [s1, inv.rZero] using scCopy_exec pZero pFlag s)).1
          have hbr : gapRunStep.Runs s s1 2 (max s.size s.size) :=
            Routine.branch_runs htest hstep1
          have hdone : (Comparison.equal pFlag pOne).target s1 = some false := by
            simp [Comparison.target, s1, Store.put, inv.rOne]
          have hloop := Routine.while_step hgo hbr
            (Routine.while_done (reg := pNil) (body := gapRunStep) hdone)
          have hinv1 := inv.put_high (i := 8) (by decide) (.scalar 0)
          have hacc1 : RunAcc pBase frame acc s1 := by
            refine ⟨by simpa [s1, Store.put] using hacc.1, hacc.2.1, ?_⟩
            cases acc with
            | nil => trivial
            | cons a rest =>
                exact ⟨by simpa [s1, Store.put] using hacc.2.2.1,
                  by simpa [s1, Store.put] using hacc.2.2.2⟩
          refine ⟨s1, [], [], ?_, by simpa [MarkerGap.readWhile] using hinv1,
            by simpa using hacc1, by simp [MarkerGap.readWhile]⟩
          have hs1sz : s1.size = s.size := rfl
          exact hloop.mono (by simp [MarkerGap.readWhile, gapStepClock]) (by simp [hs1sz])
  | cons v vs ih =>
      cases remVAddrs with
      | nil => exact False.elim inv.remVCells
      | cons va vas =>
          have hgo : (Comparison.equal pFlag pOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal pCurV pNil).target s = some false := by
            simp [Comparison.target, inv.rCurV, inv.rNil]
          let s1 := (s.put pCmpLeft (.ptr va)).put pCmpRight (.ptr xAddr)
          have hcpExec : (scSeq [scCopy pCurV pCmpLeft, scCopy pTargetX pCmpRight]).exec s = some s1 := by
            have hTgt1 : (s.put pCmpLeft (.ptr va)).reg pTargetX = .ptr xAddr := by
              simpa [Store.put, Function.update_of_ne (regCastAdd_ne_natAdd regLeft 12).symm] using htgt
            simp [scSeq, Script.exec, scCopy_exec, inv.rCurV, hTgt1, s1]
          have hcp := (scSeq [scCopy pCurV pCmpLeft, scCopy pTargetX pCmpRight]).sound pNil hcpExec
          have hSymL : SymXRow s1.heap va (.point v) :=
            inv.remVCells.head_symXRow (inv.pBaseSub.trans inv.frameSub) inv.frameSub
          have hSymR : SymXRow s1.heap xAddr xVal :=
            hx.mono (inv.pBaseSub.trans inv.frameSub)
          have hs1L : s1.reg pCmpLeft = .ptr va := by
            have hne : pCmpLeft ≠ pCmpRight := fun h => by
              have := congrArg Fin.val h; simp [pCmpLeft, pCmpRight, regLeft, regRight, symReg] at this
            simp [s1, Store.put, Function.update_of_ne hne]
          have hs1R : s1.reg pCmpRight = .ptr xAddr := by simp [s1, Store.put]
          obtain ⟨s2, hcmpRun, hcmpHeap, hcmpOut, hcmpKeep⟩ :=
            symCmpX_bank_runs 16 s1 hSymL hSymR hs1L hs1R
          have hs2Keep : ∀ j : Fin 16, s2.reg (pReg j) = s.reg (pReg j) := by
            intro j
            rw [hcmpKeep j]
            change Function.update (Function.update s.reg pCmpLeft (.ptr va))
              pCmpRight (.ptr xAddr) (pReg j) = s.reg (pReg j)
            rw [Function.update_of_ne (regCastAdd_ne_natAdd regRight j).symm,
              Function.update_of_ne (regCastAdd_ne_natAdd regLeft j).symm]
          have hs2Inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs (v :: vs) (va :: vas) s2 :=
            ⟨hcmpHeap.trans inv.heap, inv.disj, inv.pBaseSub, inv.scCells, inv.scKeys, inv.scNodup,
              inv.remGCells, inv.remVCells,
              (hs2Keep 0).trans inv.rCurGap, (hs2Keep 1).trans inv.rCurV,
              (hs2Keep 2).trans inv.rOutHead, (hs2Keep 3).trans inv.rOutTail,
              (hs2Keep 4).trans inv.rNil, (hs2Keep 5).trans inv.rZero,
              (hs2Keep 6).trans inv.rOne, (hs2Keep 7).trans inv.rTwo⟩
          have hs2Acc : RunAcc pBase frame acc s2 := by
            refine ⟨(hs2Keep 9).trans hacc.1, hacc.2.1, ?_⟩
            cases acc with
            | nil => trivial
            | cons a rest =>
                exact ⟨(hs2Keep 10).trans hacc.2.2.1, (hs2Keep 11).trans hacc.2.2.2⟩
          have hs2Size : s2.size = s.size := congrArg (fun h => h.keys.card) hcmpHeap
          have hs1Size : s1.size = s.size := rfl
          have hcpCost : (scSeq [scCopy pCurV pCmpLeft, scCopy pTargetX pCmpRight]).cost = 4 := by decide
          cases hlt : symLtX (.point v) xVal with
          | false =>
              have hnotLt : ¬ (encode (symCmpX (.point v) xVal) < 0) := by
                rw [encode_lt_zero_iff]
                intro hEq
                simp [symLtX, hEq] at hlt
              have hbrTest : (Comparison.less pCmpOut pZero).target s2 = some false := by
                simp [Comparison.target, pCmpOut, hcmpOut, hs2Inv.rZero, hnotLt]
              let s3 := s2.put pFlag (.scalar 0)
              have hset0 := ((scCopy pZero pFlag).sound pNil
                (by simpa [s3, hs2Inv.rZero] using scCopy_exec pZero pFlag s2)).1
              have hbr1 := Routine.branch_runs (P := gapRunTakeScript.code pNil) hbrTest hset0
              have hbody := Routine.branch_runs (P := (scCopy pZero pFlag).code pNil) htest
                (Routine.seq_runs pNil hcp.1 (Routine.seq_runs pNil hcmpRun hbr1))
              have hdone : (Comparison.equal pFlag pOne).target s3 = some false := by
                simp [Comparison.target, s3, Store.put, hs2Inv.rOne]
              have hloop := Routine.while_step hgo hbody
                (Routine.while_done (reg := pNil) (body := gapRunStep) hdone)
              have hinv3 := hs2Inv.put_high (i := 8) (by decide) (.scalar 0)
              have hacc3 : RunAcc pBase frame acc s3 := by
                refine ⟨by simpa [s3, Store.put] using hs2Acc.1, hs2Acc.2.1, ?_⟩
                cases acc with
                | nil => trivial
                | cons a rest =>
                    exact ⟨by simpa [s3, Store.put] using hs2Acc.2.2.1,
                      by simpa [s3, Store.put] using hs2Acc.2.2.2⟩
              have hs3Size : (s2.put pFlag (.scalar 0)).size = s.size := hs2Size
              have hset0Cost : (scCopy pZero pFlag).cost = 1 := rfl
              refine ⟨s3, va :: vas, [], ?_, by simpa [MarkerGap.readWhile, hlt] using hinv3,
                by simpa using hacc3, by simp [MarkerGap.readWhile, hlt]⟩
              exact hloop.mono
                (by simp [MarkerGap.readWhile, hlt, gapStepClock, hcpCost, hset0Cost]; omega)
                (by simp [hs1Size, hs2Size, hs3Size])
          | true =>
              have hIsLt : encode (symCmpX (.point v) xVal) < 0 := by
                rw [encode_lt_zero_iff]
                simpa [symLtX] using hlt
              have hbrTest : (Comparison.less pCmpOut pZero).target s2 = some true := by
                simp [Comparison.target, pCmpOut, hcmpOut, hs2Inv.rZero, hIsLt]
              rcases hs2Inv.remVCells.1 with ⟨vRow, ptAddr, hvLk, hv0, hv1, hv2, hvPt⟩
              have hvLk2 : s2.heap.lookup va = some vRow := hs2Inv.frameSub _ _ hvLk
              let s2a := if acc.isEmpty then s2.put pFirstCell (.ptr va) else s2
              have hbrFirst : (Script.branch (.equal pCount pZero) (scCopy pCurV pFirstCell) .skip).exec s2 =
                  some s2a := by
                cases acc with
                | nil =>
                    have ht0 : (Comparison.equal pCount pZero).target s2 = some true := by
                      simp [Comparison.target, hs2Acc.1, hs2Inv.rZero]
                    simp [Script.exec, ht0, scCopy_exec, hs2Inv.rCurV, s2a]
                | cons a rest =>
                    have hne0 : (rest.length : ℝ) + 1 ≠ 0 := by positivity
                    have ht0 : (Comparison.equal pCount pZero).target s2 = some false := by
                      simp [Comparison.target, hs2Acc.1, hs2Inv.rZero, hne0]
                    simp [Script.exec, ht0, s2a]
              have hs2aInv : GapInv pBase frame scRows scs scAddrs remG remGAddrs (v :: vs) (va :: vas) s2a := by
                cases acc with
                | nil => exact hs2Inv.put_high (i := 10) (by decide) (.ptr va)
                | cons _ _ => exact hs2Inv
              have hs2aCount : s2a.reg pCount = .scalar (acc.length : ℝ) := by
                cases acc with
                | nil => simpa [s2a, Store.put] using hs2Acc.1
                | cons _ _ => exact hs2Acc.1
              have hs2aFlag : s2a.reg pFlag = .scalar 1 := by
                cases acc with
                | nil => simpa [s2a, Store.put] using (hs2Keep 8).trans hflag
                | cons _ _ => exact (hs2Keep 8).trans hflag
              have hs2aTgt : s2a.reg pTargetX = .ptr xAddr := by
                cases acc with
                | nil => simpa [s2a, Store.put] using (hs2Keep 12).trans htgt
                | cons _ _ => exact (hs2Keep 12).trans htgt
              let s2b := s2a.put pLastCell (.ptr va)
              let s2c := s2b.put pCount (.scalar ((acc.length : ℝ) + 1))
              let s3 := s2c.put pCurV (Arena.front vas .nil)
              have heLast : (scCopy pCurV pLastCell).exec s2a = some s2b := by
                simpa [s2b, hs2aInv.rCurV] using scCopy_exec pCurV pLastCell s2a
              have hs2bCount : s2b.reg pCount = .scalar (acc.length : ℝ) := by
                simpa [s2b, Store.put] using hs2aCount
              have hs2bOne : s2b.reg pOne = .scalar 1 := by
                simpa [s2b, Store.put] using hs2aInv.rOne
              have heAdd : (scAdd pCount pOne pCount).exec s2b = some s2c :=
                scAdd_exec pCount pOne pCount s2b hs2bCount hs2bOne
              have hs2cCurV : s2c.reg pCurV = .ptr va := by
                simpa [s2c, s2b, Store.put] using hs2aInv.rCurV
              have hs2cHeap : s2c.heap = s2.heap := by
                cases acc <;> rfl
              have heAdv : (scRead pCurV 2 pCurV).exec s2c = some s3 := by
                have hvLk2c : s2c.heap.lookup va = some vRow := by rw [hs2cHeap]; exact hvLk2
                have h := scRead_exec pCurV 2 pCurV s2c hs2cCurV hvLk2c
                rw [hv2] at h
                exact h
              have hTakeExec : gapRunTakeScript.exec s2 = some s3 :=
                scSeq_cons_exec _ _ hbrFirst (scSeq_cons_exec _ _ heLast
                  (scSeq_cons_exec _ _ heAdd (scSeq_cons_exec _ _ heAdv rfl)))
              have hTake := gapRunTakeScript.sound pNil hTakeExec
              have hbr1 := Routine.branch_runs (Q := (scCopy pZero pFlag).code pNil) hbrTest hTake.1
              have hbody := Routine.branch_runs (P := (scCopy pZero pFlag).code pNil) htest
                (Routine.seq_runs pNil hcp.1 (Routine.seq_runs pNil hcmpRun hbr1))
              have hinv3 : GapInv pBase frame scRows scs scAddrs remG remGAddrs vs vas s3 :=
                ((hs2aInv.put_high (i := 11) (by decide) (.ptr va)).put_high
                  (i := 9) (by decide) (.scalar ((acc.length : ℝ) + 1))).advanceV
              have hacc3 : RunAcc pBase frame (acc ++ [(v, va)]) s3 := by
                refine ⟨?_, ?_, ?_⟩
                · simp [s3, s2c, Store.put]
                · intro x hxMem
                  rcases List.mem_append.mp hxMem with hxOld | hxNew
                  · exact hs2Acc.2.1 x hxOld
                  · simp only [List.mem_singleton] at hxNew
                    subst hxNew
                    exact ⟨vRow, ptAddr, hvLk, hv0, hv1, hvPt⟩
                · cases acc with
                  | nil =>
                      simp [s3, s2c, s2b, s2a, Store.put]
                  | cons a rest =>
                      refine ⟨?_, ?_⟩
                      · simpa [s3, s2c, s2b, s2a, Store.put] using hs2Acc.2.2.1
                      · simp [s3, s2c, s2b, Store.put, List.getLast_append_of_ne_nil]
              have hs3Flag : s3.reg pFlag = .scalar 1 := by
                simpa [s3, s2c, s2b, Store.put] using hs2aFlag
              have hs3Tgt : s3.reg pTargetX = .ptr xAddr := by
                simpa [s3, s2c, s2b, Store.put] using hs2aTgt
              obtain ⟨t, remVAddrs', tailAcc, hTailRun, hTailInv, hTailAcc, hTailMap⟩ :=
                ih hinv3 hacc3 hs3Flag hs3Tgt
              have hloop := Routine.while_step hgo hbody hTailRun
              have hs3Size : s3.size = s.size := by
                change s2c.heap.keys.card = s.size
                rw [hs2cHeap]
                exact hs2Size
              have hStepBound : symCmpXClock + gapRunTakeScript.cost + 20 ≤ gapStepClock := by
                unfold gapStepClock; omega
              refine ⟨t, remVAddrs', (v, va) :: tailAcc, ?_,
                by simpa [MarkerGap.readWhile, hlt] using hTailInv,
                by simpa [List.append_assoc] using hTailAcc,
                by simp [MarkerGap.readWhile, hlt, hTailMap]⟩
              exact hloop.mono
                (by simp only [MarkerGap.readWhile, hlt, ite_true, List.length_cons,
                  hcpCost, Nat.add_mul]; omega)
                (by simp only [hs1Size, hs2Size, hs3Size]; omega)

private theorem gapEmitShortcut_runs {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint}
    {runTaken : List TaggedPoint} {acc : List (TaggedPoint × ℕ)}
    {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s)
    (hacc : RunAcc pBase frame acc s)
    (hmap : acc.map Prod.fst = runTaken) :
    ∃ t scRows' newScAddrs,
      gapEmitShortcut.Runs s t gapStepClock (s.size + (symCutRun runTaken).toList.length) ∧
      GapInv pBase frame scRows' (scs ++ (symCutRun runTaken).toList) (scAddrs ++ newScAddrs)
        remG remGAddrs remV remVAddrs t := by
  have hlenEq : acc.length = runTaken.length := by rw [← hmap, List.length_map]
  cases hrt : runTaken with
  | nil =>
      have hnotGt : ¬ ((2 : ℝ) < (acc.length : ℝ)) := by rw [hlenEq, hrt]; norm_num
      have htest : (Comparison.less pTwo pCount).target s = some false := by
        simp [Comparison.target, inv.rTwo, hacc.1, hnotGt]
      have hbr := Routine.branch_runs (Q := Routine.skip GapRegs 10)
        (P := Routine.seq pNil ((scSeq [scCopy pFirstCell pCmpLeft, scCopy pLastCell pCmpRight]).code pNil)
          (Routine.seq pNil (symCmpXRoutine.bank 16)
            (Routine.branch (.less pCmpOut pZero) appendShortcutCell (Routine.skip GapRegs 10))))
        htest (Routine.skip_runs s)
      refine ⟨s, scRows, [], ?_, by simpa [symCutRun] using inv⟩
      exact hbr.mono (by unfold gapStepClock; omega) (by simp [symCutRun])
  | cons a rest1 =>
      cases rest1 with
      | nil =>
          have hnotGt : ¬ ((2 : ℝ) < (acc.length : ℝ)) := by rw [hlenEq, hrt]; norm_num
          have htest : (Comparison.less pTwo pCount).target s = some false := by
            simp [Comparison.target, inv.rTwo, hacc.1, hnotGt]
          have hbr := Routine.branch_runs (Q := Routine.skip GapRegs 10)
            (P := Routine.seq pNil ((scSeq [scCopy pFirstCell pCmpLeft, scCopy pLastCell pCmpRight]).code pNil)
              (Routine.seq pNil (symCmpXRoutine.bank 16)
                (Routine.branch (.less pCmpOut pZero) appendShortcutCell (Routine.skip GapRegs 10))))
            htest (Routine.skip_runs s)
          refine ⟨s, scRows, [], ?_, by simpa [symCutRun] using inv⟩
          exact hbr.mono (by unfold gapStepClock; omega) (by simp [symCutRun])
      | cons b rest2 =>
          cases rest2 with
          | nil =>
              have hnotGt : ¬ ((2 : ℝ) < (acc.length : ℝ)) := by rw [hlenEq, hrt]; norm_num
              have htest : (Comparison.less pTwo pCount).target s = some false := by
                simp [Comparison.target, inv.rTwo, hacc.1, hnotGt]
              have hbr := Routine.branch_runs (Q := Routine.skip GapRegs 10)
                (P := Routine.seq pNil ((scSeq [scCopy pFirstCell pCmpLeft, scCopy pLastCell pCmpRight]).code pNil)
                  (Routine.seq pNil (symCmpXRoutine.bank 16)
                    (Routine.branch (.less pCmpOut pZero) appendShortcutCell (Routine.skip GapRegs 10))))
                htest (Routine.skip_runs s)
              refine ⟨s, scRows, [], ?_, by simpa [symCutRun] using inv⟩
              exact hbr.mono (by unfold gapStepClock; omega) (by simp [symCutRun])
          | cons c rest3 =>
              have hGt : (2 : ℝ) < (acc.length : ℝ) := by
                rw [hlenEq, hrt]
                have : (3 : ℕ) ≤ (a :: b :: c :: rest3).length := by simp
                exact_mod_cast (show 2 < (a :: b :: c :: rest3).length by omega)
              have htest : (Comparison.less pTwo pCount).target s = some true := by
                simp [Comparison.target, inv.rTwo, hacc.1, hGt]
              cases acc with
              | nil => simp [hrt] at hlenEq
              | cons aPair accTail =>
                  have haFst : aPair.1 = a := by
                    have := congrArg List.head? hmap
                    simp [hrt] at this
                    exact this
                  let z := (c :: rest3).getLast (by simp)
                  let lastPair := (aPair :: accTail).getLast (by simp)
                  have hzFst : lastPair.1 = z := by
                    have hlastMap : ((aPair :: accTail).map Prod.fst).getLast (by simp) =
                        (a :: b :: c :: rest3).getLast (by simp) := by
                      congr 1
                      simpa [hrt] using hmap
                    rw [List.getLast_map] at hlastMap
                    simpa [lastPair, z, List.getLast_cons] using hlastMap
                  have haccFirst : s.reg pFirstCell = .ptr aPair.2 := hacc.2.2.1
                  have haccLast : s.reg pLastCell = .ptr lastPair.2 := hacc.2.2.2
                  obtain ⟨rowL, lPtAddr, hRowL, hL0, hL1, hPtL⟩ :=
                    hacc.2.1 aPair List.mem_cons_self
                  obtain ⟨rowR, rPtAddr, hRowR, hR0, hR1, hPtR⟩ :=
                    hacc.2.1 lastPair (List.getLast_mem _)
                  let s1 := (s.put pCmpLeft (.ptr aPair.2)).put pCmpRight (.ptr lastPair.2)
                  have hcpExec : (scSeq [scCopy pFirstCell pCmpLeft, scCopy pLastCell pCmpRight]).exec s =
                      some s1 := by
                    have hLast1 : (s.put pCmpLeft (.ptr aPair.2)).reg pLastCell = .ptr lastPair.2 := by
                      simpa [Store.put, Function.update_of_ne (regCastAdd_ne_natAdd regLeft 11).symm] using haccLast
                    simp [scSeq, Script.exec, scCopy_exec, haccFirst, hLast1, s1]
                  have hcp := (scSeq [scCopy pFirstCell pCmpLeft, scCopy pLastCell pCmpRight]).sound pNil hcpExec
                  have hcpCost : (scSeq [scCopy pFirstCell pCmpLeft, scCopy pLastCell pCmpRight]).cost = 4 := by decide
                  have hSymL : SymXRow s1.heap aPair.2 (.point a) :=
                    ⟨rowL, lPtAddr, inv.frameSub _ _ hRowL, hL0, hL1,
                      (haFst ▸ hPtL).mono (inv.pBaseSub.trans inv.frameSub)⟩
                  have hSymR : SymXRow s1.heap lastPair.2 (.point z) :=
                    ⟨rowR, rPtAddr, inv.frameSub _ _ hRowR, hR0, hR1,
                      (hzFst ▸ hPtR).mono (inv.pBaseSub.trans inv.frameSub)⟩
                  have hs1L : s1.reg pCmpLeft = .ptr aPair.2 := by
                    have hne : pCmpLeft ≠ pCmpRight := fun h => by
                      have := congrArg Fin.val h; simp [pCmpLeft, pCmpRight, regLeft, regRight, symReg] at this
                    simp [s1, Store.put, Function.update_of_ne hne]
                  have hs1R : s1.reg pCmpRight = .ptr lastPair.2 := by simp [s1, Store.put]
                  obtain ⟨s2, hcmpRun, hcmpHeap, hcmpOut, hcmpKeep⟩ :=
                    symCmpX_bank_runs 16 s1 hSymL hSymR hs1L hs1R
                  have hs2Keep : ∀ j : Fin 16, s2.reg (pReg j) = s.reg (pReg j) := by
                    intro j
                    rw [hcmpKeep j]
                    change Function.update (Function.update s.reg pCmpLeft (.ptr aPair.2))
                      pCmpRight (.ptr lastPair.2) (pReg j) = s.reg (pReg j)
                    rw [Function.update_of_ne (regCastAdd_ne_natAdd regRight j).symm,
                      Function.update_of_ne (regCastAdd_ne_natAdd regLeft j).symm]
                  have hs2Inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s2 :=
                    ⟨hcmpHeap.trans inv.heap, inv.disj, inv.pBaseSub, inv.scCells, inv.scKeys,
                      inv.scNodup, inv.remGCells, inv.remVCells,
                      (hs2Keep 0).trans inv.rCurGap, (hs2Keep 1).trans inv.rCurV,
                      (hs2Keep 2).trans inv.rOutHead, (hs2Keep 3).trans inv.rOutTail,
                      (hs2Keep 4).trans inv.rNil, (hs2Keep 5).trans inv.rZero,
                      (hs2Keep 6).trans inv.rOne, (hs2Keep 7).trans inv.rTwo⟩
                  have hs1Size : s1.size = s.size := rfl
                  have hs2Size : s2.size = s.size := congrArg (fun h => h.keys.card) hcmpHeap
                  cases hlt : symLtX (.point a) (.point z) with
                  | false =>
                      have hnotLt : ¬ (encode (symCmpX (.point a) (.point z)) < 0) := by
                        rw [encode_lt_zero_iff]
                        intro hEq
                        simp [symLtX, hEq] at hlt
                      have hbrTest : (Comparison.less pCmpOut pZero).target s2 = some false := by
                        simp [Comparison.target, pCmpOut, hcmpOut, hs2Inv.rZero, hnotLt]
                      have hbr1 := Routine.branch_runs (P := appendShortcutCell) hbrTest (Routine.skip_runs s2)
                      have hbr := Routine.branch_runs (Q := Routine.skip GapRegs 10) htest
                        (Routine.seq_runs pNil hcp.1 (Routine.seq_runs pNil hcmpRun hbr1))
                      refine ⟨s2, scRows, [], ?_, by simpa [symCutRun, z, hlt] using hs2Inv⟩
                      exact hbr.mono
                        (by unfold gapStepClock; rw [hcpCost]; omega)
                        (by simp [symCutRun, z, hlt, hs1Size, hs2Size])
                  | true =>
                      have hIsLt : encode (symCmpX (.point a) (.point z)) < 0 := by
                        rw [encode_lt_zero_iff]
                        simpa [symLtX] using hlt
                      have hbrTest : (Comparison.less pCmpOut pZero).target s2 = some true := by
                        simp [Comparison.target, pCmpOut, hcmpOut, hs2Inv.rZero, hIsLt]
                      obtain ⟨t, scRows', aNew, hAppRun, hAppInv⟩ :=
                        appendShortcutCell_runs hs2Inv ((hs2Keep 10).trans haccFirst)
                          ((hs2Keep 11).trans haccLast) hRowL hL1 (haFst ▸ hPtL)
                          hRowR hR1 (hzFst ▸ hPtR)
                      have hbr1 := Routine.branch_runs (Q := Routine.skip GapRegs 10) hbrTest hAppRun
                      have hbr := Routine.branch_runs (Q := Routine.skip GapRegs 10) htest
                        (Routine.seq_runs pNil hcp.1 (Routine.seq_runs pNil hcmpRun hbr1))
                      refine ⟨t, scRows', [aNew], ?_, by simpa [symCutRun, z, hlt] using hAppInv⟩
                      exact hbr.mono
                        (by unfold gapStepClock; rw [hcpCost]; omega)
                        (by simp [symCutRun, z, hlt, hs1Size, hs2Size])

private theorem gapOuterLoop_runs {pBase frame scRows : HeapFrame.Rows 10}
    {scs : List SymShortcut} {scAddrs remGAddrs remVAddrs : List ℕ}
    {remG : List SymGap} {remV : List TaggedPoint} {s : Store GapRegs 10}
    (inv : GapInv pBase frame scRows scs scAddrs remG remGAddrs remV remVAddrs s)
    (hflag : s.reg pFlag = .scalar 1) :
    ∃ t scRows' newScAddrs remVEnd remVEndAddrs,
      (Routine.repeatWhile (.equal pFlag pOne) pNil gapOuterStep).Runs s t
        ((4 * remG.length + remV.length + 1) * (gapStepClock + 10) + 1)
        (s.size + (symGapScan remG remV).length) ∧
      GapInv pBase frame scRows' (scs ++ symGapScan remG remV) (scAddrs ++ newScAddrs)
        [] [] remVEnd remVEndAddrs t := by
  induction remG generalizing scRows scs scAddrs remGAddrs remV remVAddrs s with
  | nil =>
      cases remGAddrs with
      | cons _ _ => exact False.elim inv.remGCells
      | nil =>
          have hgo : (Comparison.equal pFlag pOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal pCurGap pNil).target s = some true := by
            simp [Comparison.target, inv.rCurGap, inv.rNil]
          let s1 := s.put pFlag (.scalar 0)
          have hstep := ((scCopy pZero pFlag).sound pNil
            (by simpa [s1, inv.rZero] using scCopy_exec pZero pFlag s)).1
          have hbr : gapOuterStep.Runs s s1 2 (max s.size s.size) :=
            Routine.branch_runs htest hstep
          have hdone : (Comparison.equal pFlag pOne).target s1 = some false := by
            simp [Comparison.target, s1, Store.put, inv.rOne]
          have hloop := Routine.while_step hgo hbr
            (Routine.while_done (reg := pNil) (body := gapOuterStep) hdone)
          have hinv1 := inv.put_high (i := 8) (by decide) (.scalar 0)
          refine ⟨s1, scRows, [], remV, remVAddrs, ?_, by simpa [symGapScan] using hinv1⟩
          have hs1sz : s1.size = s.size := rfl
          refine hloop.mono ?_ (by simp [symGapScan, hs1sz])
          simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
          have hmul : 1 * (gapStepClock + 10) ≤ (remV.length + 1) * (gapStepClock + 10) :=
            Nat.mul_le_mul_right _ (by omega)
          unfold gapStepClock at hmul ⊢
          omega
  | cons g gs ih =>
      cases remGAddrs with
      | nil => exact False.elim inv.remGCells
      | cons ga gas =>
          have hgo : (Comparison.equal pFlag pOne).target s = some true := by
            simp [Comparison.target, hflag, inv.rOne]
          have htest : (Comparison.equal pCurGap pNil).target s = some false := by
            simp [Comparison.target, inv.rCurGap, inv.rNil]
          rcases inv.remGCells.1 with ⟨gRow, loAddr, hiAddr, hgLk, hg0, hg1, hg2, hlo, hhi⟩
          -- Step 1: read loAddr
          let s1 := s.put pTargetX (.ptr loAddr)
          have hRdLo := ((scRead pCurGap 0 pTargetX).sound pNil
            (by simpa [s1, hg0] using scRead_exec pCurGap 0 pTargetX s inv.rCurGap (inv.frameSub _ _ hgLk))).1
          have hinv1 := inv.put_high (i := 12) (by decide) (.ptr loAddr)
          -- Step 2: gapPreLoop
          let s1' := s1.put pFlag (.scalar 1)
          have hs1One : s1.reg pOne = .scalar 1 := hinv1.rOne
          have hPreInit : ((scCopy pOne pFlag).code pNil).Runs s1 s1' 1 s1.size :=
            ((scCopy pOne pFlag).sound pNil
              (by simpa [s1', hs1One] using scCopy_exec pOne pFlag s1)).1
          have hinv1' : GapInv pBase frame scRows scs scAddrs (g :: gs) (ga :: gas) remV remVAddrs s1' :=
            hinv1.put_high (i := 8) (by decide) (.scalar 1)
          have hs1'Tgt : s1'.reg pTargetX = .ptr loAddr := by simp [s1', s1, Store.put]
          let pre := MarkerGap.readWhile (fun p => symLeX (.point p) g.lo) remV
          obtain ⟨s2, preRestAddrs, hPreBody, hinv2⟩ :=
            gapPreLoop_body_runs hinv1' (by simp [s1', Store.put]) hs1'Tgt hlo
          have hPreRun : gapPreLoop.Runs s1 s2 ((pre.taken.length + 1) * (gapStepClock + 2) + 3) s.size := by
            have hs := Routine.seq_runs pNil hPreInit hPreBody
            have hsz1 : s1.size = s.size := rfl
            have hsz1' : s1'.size = s.size := rfl
            refine hs.mono ?_ (by rw [hsz1, hsz1', max_self])
            change 1 + 1 + ((pre.taken.length + 1) * (gapStepClock + 2) + 1) ≤ _
            omega
          -- Step 3: read hiAddr
          let s3 := s2.put pTargetX (.ptr hiAddr)
          have hRdHi := ((scRead pCurGap 1 pTargetX).sound pNil
            (by simpa [s3, hg1] using scRead_exec pCurGap 1 pTargetX s2 hinv2.rCurGap (hinv2.frameSub _ _ hgLk))).1
          have hinv3 := hinv2.put_high (i := 12) (by decide) (.ptr hiAddr)
          -- Step 4: gapRunLoop
          let s3' := (s3.put pCount (.scalar 0)).put pFlag (.scalar 1)
          have hRunInitExec : (scSeq [scCopy pZero pCount, scCopy pOne pFlag]).exec s3 = some s3' := by
            have h1 : (s3.put pCount (.scalar 0)).reg pOne = .scalar 1 :=
              (Function.update_of_ne (pReg_ne (by decide) : pOne ≠ pCount) ..).trans hinv3.rOne
            have h0 : s3.reg pZero = .scalar 0 := hinv3.rZero
            simp [scSeq, Script.exec, scCopy_exec, h0, h1, s3']
          have hRunInit := (scSeq [scCopy pZero pCount, scCopy pOne pFlag]).sound pNil hRunInitExec
          have hRunInitCost : (scSeq [scCopy pZero pCount, scCopy pOne pFlag]).cost = 4 := by decide
          have hinv3' : GapInv pBase frame scRows scs scAddrs (g :: gs) (ga :: gas) pre.rest preRestAddrs s3' :=
            (hinv3.put_high (i := 9) (by decide) (.scalar 0)).put_high (i := 8) (by decide) (.scalar 1)
          have hacc3' : RunAcc pBase frame [] s3' :=
            ⟨by simp [s3', Store.put], fun _ h => by simp at h, trivial⟩
          have hs3'Tgt : s3'.reg pTargetX = .ptr hiAddr := by simp [s3', s3, Store.put]
          let run := MarkerGap.readWhile (fun p => symLtX (.point p) g.hi) pre.rest
          obtain ⟨s4, runRestAddrs, accRun, hRunBody, hinv4, hacc4, hmap4⟩ :=
            gapRunLoop_body_runs hinv3' hacc3' (by simp [s3', Store.put]) hs3'Tgt hhi
          have hs2Size : s2.size = s.size := by rw [hinv2.size_eq, inv.size_eq]
          have hs3Size : s3.size = s.size := hs2Size
          have hs3'Size : s3'.size = s.size := hs2Size
          have hRunLoop : gapRunLoop.Runs s3 s4 ((run.taken.length + 1) * (gapStepClock + 2) + 6) s.size := by
            have hs := Routine.seq_runs pNil hRunInit.1 hRunBody
            refine hs.mono ?_ (by rw [hs3Size, hs3'Size, max_self])
            change _ + 1 + ((run.taken.length + 1) * (gapStepClock + 2) + 1) ≤ _
            rw [hRunInitCost]; omega
          -- Step 5: gapEmitShortcut
          simp only [List.nil_append] at hacc4
          obtain ⟨s5, scRows1, stepScAddrs, hEmitRun, hinv5⟩ :=
            gapEmitShortcut_runs hinv4 hacc4 hmap4
          have hs4Size : s4.size = s.size := by rw [hinv4.size_eq, inv.size_eq]
          have hStepLen : stepScAddrs.length = (symCutRun run.taken).toList.length := by
            have hl1 : (scAddrs ++ stepScAddrs).length = (scs ++ (symCutRun run.taken).toList).length :=
              hinv5.scCells.length_eq
            have hl2 := inv.scCells.length_eq
            simp only [List.length_append] at hl1
            omega
          have hs5Size : s5.size = s.size + (symCutRun run.taken).toList.length := by
            rw [hinv5.size_eq, inv.size_eq, List.length_append, hStepLen]
            omega
          -- Step 6: advance pCurGap and set pFlag := 1
          let s6 := (s5.put pCurGap (Arena.front gas .nil)).put pFlag (.scalar 1)
          have hAdvExec : (scSeq [scRead pCurGap 2 pCurGap, scCopy pOne pFlag]).exec s5 = some s6 := by
            have hRd := scRead_exec pCurGap 2 pCurGap s5 hinv5.rCurGap (hinv5.frameSub _ _ hgLk)
            have h1 : (s5.put pCurGap (Arena.front gas .nil)).reg pOne = .scalar 1 :=
              (Function.update_of_ne (pReg_ne (by decide) : pOne ≠ pCurGap) ..).trans hinv5.rOne
            simp [scSeq, Script.exec, hRd, hg2, scCopy_exec, h1, s6]
          have hAdv := (scSeq [scRead pCurGap 2 pCurGap, scCopy pOne pFlag]).sound pNil hAdvExec
          have hAdvCost : (scSeq [scRead pCurGap 2 pCurGap, scCopy pOne pFlag]).cost = 4 := by decide
          have hinv6 : GapInv pBase frame scRows1 (scs ++ (symCutRun run.taken).toList)
              (scAddrs ++ stepScAddrs) gs gas run.rest runRestAddrs s6 :=
            hinv5.advanceGap.put_high (i := 8) (by decide) (.scalar 1)
          have hBody := Routine.branch_runs (P := (scCopy pZero pFlag).code pNil) htest
            (Routine.seq_runs pNil hRdLo
              (Routine.seq_runs pNil hPreRun
                (Routine.seq_runs pNil hRdHi
                  (Routine.seq_runs pNil hRunLoop
                    (Routine.seq_runs pNil hEmitRun hAdv.1)))))
          obtain ⟨t, scRows', tailScAddrs, remVEnd, remVEndAddrs, hTailRun, hTailInv⟩ :=
            ih hinv6 (by simp [s6, Store.put])
          have hloop := Routine.while_step hgo hBody hTailRun
          have hPreCost : pre.taken.length + pre.rest.length = remV.length ∧
              pre.visits = pre.taken.length + 1 :=
            MarkerGap.readWhile_cost (fun p => symLeX (.point p) g.lo) remV
          have hRunCost : run.taken.length + run.rest.length = pre.rest.length ∧
              run.visits = run.taken.length + 1 :=
            MarkerGap.readWhile_cost (fun p => symLtX (.point p) g.hi) pre.rest
          have hRdLoCost : (scRead pCurGap 0 pTargetX).cost = 1 := rfl
          have hRdHiCost : (scRead pCurGap 1 pTargetX).cost = 1 := rfl
          have hs6Size : s6.size = s.size + (symCutRun run.taken).toList.length := hs5Size
          have hScanLen : (symGapScan (g :: gs) remV).length =
              (symCutRun run.taken).toList.length + (symGapScan gs run.rest).length := by
            change ((symCutRun run.taken).toList ++ symGapScan gs run.rest).length = _
            rw [List.length_append]
          refine ⟨t, scRows', stepScAddrs ++ tailScAddrs, remVEnd, remVEndAddrs, ?_,
            by simpa [symGapScan, List.append_assoc] using hTailInv⟩
          refine hloop.mono ?_ ?_
          · rw [hAdvCost, hRdLoCost, hRdHiCost]
            have hle1 : (pre.taken.length + 1) * (gapStepClock + 2) ≤
                (pre.taken.length + 1) * (gapStepClock + 10) := Nat.mul_le_mul_left _ (by omega)
            have hle2 : (run.taken.length + 1) * (gapStepClock + 2) ≤
                (run.taken.length + 1) * (gapStepClock + 10) := Nat.mul_le_mul_left _ (by omega)
            have hdist : (pre.taken.length + 1) * (gapStepClock + 10) +
                (run.taken.length + 1) * (gapStepClock + 10) +
                (4 * gs.length + run.rest.length + 1) * (gapStepClock + 10) +
                2 * (gapStepClock + 10) =
                (4 * (gs.length + 1) + remV.length + 1) * (gapStepClock + 10) := by
              have hsum : (pre.taken.length + 1) + (run.taken.length + 1) +
                  (4 * gs.length + run.rest.length + 1) + 2 =
                  4 * (gs.length + 1) + remV.length + 1 := by omega
              rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, hsum]
            have hExtra : gapStepClock + 30 ≤ 2 * (gapStepClock + 10) := by
              unfold gapStepClock; omega
            simp only [List.length_cons]
            omega
          · simp only [hs2Size, hs4Size, hs5Size, hs6Size, hScanLen]
            dsimp only [run]
            omega

theorem gapScanRoutine_runs
    (pBase frame : HeapFrame.Rows 10)
    (gaps : List SymGap) (gapAddrs : List ℕ)
    (V : List TaggedPoint) (vAddrs : List ℕ)
    (s : Store GapRegs 10)
    (hHeap : s.heap = frame)
    (hpBase : HeapSub pBase frame)
    (hGaps : GapCells pBase frame gaps gapAddrs)
    (hV : PtCells pBase frame V vAddrs)
    (hrGaps : s.reg pCurGap = Arena.front gapAddrs .nil)
    (hrV : s.reg pCurV = Arena.front vAddrs .nil) :
    ∃ t scRows scAddrs,
      gapScanRoutine.Runs s t
        ((gaps.length + V.length + 1) * gapScanUnitClock)
        (s.size + gaps.length) ∧
      t.heap = scRows ∪ frame ∧
      scRows.Disjoint frame ∧
      ShortcutCells pBase scRows (symGapScan gaps V) scAddrs ∧
      scRows.keys = scAddrs.toFinset ∧ scAddrs.Nodup ∧
      scRows.keys.card = (symGapScan gaps V).length ∧
      scRows.keys.card ≤ gaps.length ∧
      t.reg pOutHead = Arena.front scAddrs .nil ∧
      SymShortcutList t.heap (t.reg pOutHead) (symGapScan gaps V) scAddrs := by
  let s1 := ((((((s.put pNil .nil).put pZero (.scalar 0)).put pOne (.scalar 1)).put
    pTwo (.scalar 2)).put pOutHead .nil).put pOutTail .nil).put pFlag (.scalar 1)
  have hInitExec : gapInitScript.exec s = some s1 := by
    have hOne6 : ((((((s.put pNil .nil).put pZero (.scalar 0)).put pOne (.scalar 1)).put
        pTwo (.scalar 2)).put pOutHead .nil).put pOutTail .nil).reg pOne = .scalar 1 := by
      simp [Store.put]
    simp [gapInitScript, scSeq, Script.exec, scClear_exec, scConst_exec, scCopy_exec, hOne6, s1]
  have hInit := gapInitScript.sound pNil hInitExec
  have hInitCost : gapInitScript.cost = 14 := by decide
  have hinv1 : GapInv pBase frame ∅ [] [] gaps gapAddrs V vAddrs s1 := by
    refine ⟨?_, heap_disjoint_empty_left _, hpBase, trivial, by simp, List.nodup_nil,
      hGaps, hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s.heap = ∅ ∪ frame
      rw [hHeap, heap_empty_union]
    · simpa [s1, Store.put] using hrGaps
    · simpa [s1, Store.put] using hrV
    · simp [s1, Store.put]
    · simp [s1, Store.put, Arena.back]
    · simp [s1, Store.put]
    · simp [s1, Store.put]
    · simp [s1, Store.put]
    · simp [s1, Store.put]
  obtain ⟨t, scRows, scAddrs, _, _, hOuterRun, hinv2⟩ :=
    gapOuterLoop_runs hinv1 (by simp [s1, Store.put])
  simp only [List.nil_append] at hinv2
  have hWhole := Routine.seq_runs pNil hInit.1 hOuterRun
  have hs1sz : s1.size = s.size := rfl
  have hScLen : scAddrs.length = (symGapScan gaps V).length := hinv2.scCells.length_eq
  have hScLe : (symGapScan gaps V).length ≤ gaps.length := symGapScan_length_le gaps V
  have hScCard : scRows.keys.card = (symGapScan gaps V).length := by
    rw [hinv2.scKeys, List.toFinset_card_of_nodup hinv2.scNodup, hScLen]
  have hpBaseT : HeapSub pBase t.heap := hpBase.trans hinv2.frameSub
  have hSymSc : SymShortcutList t.heap (t.reg pOutHead) (symGapScan gaps V) scAddrs :=
    ⟨hinv2.rOutHead, hinv2.scCells.mono hpBaseT hinv2.scSub⟩
  refine ⟨t, scRows, scAddrs, ?_, hinv2.heap, hinv2.disj, hinv2.scCells,
    hinv2.scKeys, hinv2.scNodup, hScCard, hScCard ▸ hScLe, hinv2.rOutHead, hSymSc⟩
  refine hWhole.mono ?_ ?_
  · rw [hInitCost]
    have h1 : (4 * gaps.length + V.length + 1) * (gapStepClock + 10) ≤
        (4 * (gaps.length + V.length + 1)) * (gapStepClock + 10) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 4 * (gaps.length + V.length + 1) * (gapStepClock + 10) =
        (gaps.length + V.length + 1) * (4 * (gapStepClock + 10)) := by ring
    have h3 : 4 * (gapStepClock + 10) + 20 ≤ gapScanUnitClock := by
      unfold gapScanUnitClock; omega
    have h4 : 1 * 20 ≤ (gaps.length + V.length + 1) * 20 := Nat.mul_le_mul_right 20 (by omega)
    have h5 : (gaps.length + V.length + 1) * (4 * (gapStepClock + 10)) +
        (gaps.length + V.length + 1) * 20 ≤ (gaps.length + V.length + 1) * gapScanUnitClock := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ h3
    omega
  · rw [hs1sz]
    omega

/-! ### Part B.4: Hardware `.release` sweep and 3-pass `createShortcutsRoutine` -/

abbrev CreateRegs : ℕ := GuardRegs + 10

abbrev cReg (i : Fin 10) : Fin CreateRegs := Fin.natAdd GuardRegs i
abbrev cSub (r : Fin GuardRegs) : Fin CreateRegs := Fin.castAdd 10 r

abbrev cInGuards : Fin CreateRegs := cReg 0
abbrev cInMarkers : Fin CreateRegs := cReg 1
abbrev cInVertices : Fin CreateRegs := cReg 2
abbrev cInGaps : Fin CreateRegs := cReg 3
abbrev cOutSaved : Fin CreateRegs := cReg 4
abbrev cOutFresh : Fin CreateRegs := cReg 5
abbrev cFree1 : Fin CreateRegs := cReg 6
abbrev cHit2 : Fin CreateRegs := cReg 7
abbrev cUncov : Fin CreateRegs := cReg 8
abbrev cGuard : Fin CreateRegs := cReg 9

def sweepEmbed : Fin 4 ↪ Fin CreateRegs where
  toFun i := cSub (gReg ⟨i.val, by omega⟩)
  inj' := by
    intro a b h
    have hv := congrArg Fin.val h
    simp [cSub, gReg] at hv
    exact Fin.ext hv

/-- Reclaim every cell in a linked list via `Arena.sweepFrom` (hardware `.release`),
preserving all 10 top-level `CreateRegs` caller registers. -/
def sweepListRoutine (field : Fin 10) (srcReg : Fin CreateRegs) : Routine CreateRegs 10 :=
  Routine.seq cGuard
    ((scSeq [scCopy srcReg (sweepEmbed 0), scClear (sweepEmbed 3)]).code cGuard)
    (RegisterMap.program (Arena.sweepFrom 0 8 field) sweepEmbed)

private theorem sweepEmbed_ne_cReg (i : Fin 4) (j : Fin 10) : sweepEmbed i ≠ cReg j :=
  regCastAdd_ne_natAdd _ j

private theorem sweepListRoutine_runs (field : Fin 10) (srcReg : Fin CreateRegs)
    (s : Store CreateRegs 10) (xs : List ℕ) (nd : xs.Nodup)
    (spine : Arena.SpineAt (F := 8) field s.heap xs)
    (hsrc : s.reg srcReg = Arena.front xs .nil) :
    ∃ t, (sweepListRoutine field srcReg).Runs s t (4 * xs.length + 6) s.size ∧
      t.heap = Arena.clearedRows s.heap xs ∧
      ∀ j : Fin 10, t.reg (cReg j) = s.reg (cReg j) := by
  let s1 := (s.put (sweepEmbed 0) (Arena.front xs .nil)).put (sweepEmbed 3) .nil
  have hPreExec : (scSeq [scCopy srcReg (sweepEmbed 0), scClear (sweepEmbed 3)]).exec s = some s1 := by
    simp [scSeq, Script.exec, scCopy_exec, scClear_exec, hsrc, s1]
  have hPre := (scSeq [scCopy srcReg (sweepEmbed 0), scClear (sweepEmbed 3)]).sound cGuard hPreExec
  have hPreCost : (scSeq [scCopy srcReg (sweepEmbed 0), scClear (sweepEmbed 3)]).cost = 4 := rfl
  let base : Arena.Mem 0 8 := RegisterMap.gather sweepEmbed s1
  have hBaseHead : base.reg (Arena.head 0) = Arena.front xs .nil := by
    change s1.reg (sweepEmbed 0) = Arena.front xs .nil
    simp [s1, Store.put, sweepEmbed]
  have hBaseNull : base.reg (Arena.null 0) = .nil := by
    change s1.reg (sweepEmbed 3) = .nil
    simp [s1, Store.put]
  obtain ⟨t0, hSweep0, hHeap0, _, _, _⟩ :=
    Arena.sweepFrom_runs (R := 0) (F := 8) field base xs nd spine hBaseHead hBaseNull
  have hSweep := RegisterMap.runs (Arena.sweepFrom 0 8 field) sweepEmbed s1.reg hSweep0
  rw [RegisterMap.store_gather] at hSweep
  let t := RegisterMap.store sweepEmbed s1.reg t0
  have hSeq := Routine.seq_runs cGuard hPre.1 hSweep
  have hBaseSize : base.size = s.size := rfl
  refine ⟨t, ?_, hHeap0, ?_⟩
  · exact hSeq.mono (by rw [hPreCost]; omega) (by rw [hBaseSize, max_self])
  · intro j
    change RegisterMap.words sweepEmbed s1.reg t0.reg (cReg j) = s.reg (cReg j)
    rw [RegisterMap.outside sweepEmbed s1.reg t0.reg (fun i => sweepEmbed_ne_cReg i j)]
    change Function.update (Function.update s.reg (sweepEmbed 0) (Arena.front xs .nil))
      (sweepEmbed 3) .nil (cReg j) = s.reg (cReg j)
    rw [Function.update_of_ne (sweepEmbed_ne_cReg 3 j).symm,
      Function.update_of_ne (sweepEmbed_ne_cReg 0 j).symm]

def createPass1 : Routine CreateRegs 10 :=
  Routine.seq cGuard ((scSeq [scCopy cInGuards (cSub gCurG), scCopy cInMarkers (cSub gCurP)]).code cGuard)
  (Routine.seq cGuard (guardScanRoutine.bank 10)
  (Routine.seq cGuard ((scSeq [scCopy (cSub gHitHead) cOutSaved, scCopy (cSub gFreeHead) cFree1]).code cGuard)
    (sweepListRoutine 2 cFree1)))

def createPass2 : Routine CreateRegs 10 :=
  Routine.seq cGuard ((scSeq [scCopy cOutSaved (cSub gCurG), scCopy cInVertices (cSub gCurP)]).code cGuard)
  (Routine.seq cGuard (guardScanRoutine.bank 10)
  (Routine.seq cGuard ((scSeq [scCopy (cSub gHitHead) cHit2, scCopy (cSub gFreeHead) cUncov]).code cGuard)
    (sweepListRoutine 3 cHit2)))

def createPass3 : Routine CreateRegs 10 :=
  Routine.seq cGuard ((scSeq [scCopy cInGaps (cSub pCurGap), scCopy cUncov (cSub pCurV)]).code cGuard)
  (Routine.seq cGuard (gapScanRoutine.bank 10)
  (Routine.seq cGuard ((scCopy (cSub pOutHead) cOutFresh).code cGuard)
    (sweepListRoutine 2 cUncov)))

/-- Full 3-pass physical shortcut-creation routine over `symCmpXRoutine`:
Pass 1 (`guardScanRoutine` on `(G, markers)` → `(saved, free1)`), hardware `.release` of `free1`,
Pass 2 (`guardScanRoutine` on `(saved, vertices)` → `(hit2, uncov)`), hardware `.release` of `hit2`,
Pass 3 (`gapScanRoutine` on `(gaps, uncov)` → `fresh`), hardware `.release` of `uncov`. -/
def createShortcutsRoutine : Routine CreateRegs 10 :=
  Routine.seq cGuard createPass1 (Routine.seq cGuard createPass2 createPass3)

def createShortcutsUnitClock : ℕ :=
  2 * guardScanUnitClock + gapScanUnitClock + 100

private theorem cSub_ne_cReg (r : Fin GuardRegs) (j : Fin 10) : cSub r ≠ cReg j :=
  regCastAdd_ne_natAdd r j

private theorem cReg_ne {i j : Fin 10} (h : i ≠ j) : cReg i ≠ cReg j :=
  regNatAdd_ne_of_ne h

private theorem createPass1_runs
    (frame : HeapFrame.Rows 10)
    (G : List SymCutGuard) (gAddrs : List ℕ)
    (markers : List TaggedPoint) (mAddrs : List ℕ)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = frame)
    (hG : SymGuardList frame (s.reg cInGuards) G gAddrs)
    (hM : SymPtList frame (s.reg cInMarkers) markers mAddrs) :
    let linked := symGuardScan G markers
    ∃ t savedRows savedAddrs,
      createPass1.Runs s t
        ((G.length + markers.length + 1) * guardScanUnitClock + 4 * markers.length + 17)
        (s.size + G.length + markers.length) ∧
      t.heap = savedRows ∪ frame ∧
      savedRows.Disjoint frame ∧
      GuardCells frame savedRows linked.1 savedAddrs ∧
      savedRows.keys = savedAddrs.toFinset ∧ savedAddrs.Nodup ∧
      savedRows.keys.card = linked.1.length ∧ savedRows.keys.card ≤ G.length ∧
      t.reg cOutSaved = Arena.front savedAddrs .nil ∧
      t.reg cInGuards = s.reg cInGuards ∧
      t.reg cInMarkers = s.reg cInMarkers ∧
      t.reg cInVertices = s.reg cInVertices ∧
      t.reg cInGaps = s.reg cInGaps := by
  let linked := symGuardScan G markers
  let s1 := (s.put (cSub gCurG) (Arena.front gAddrs .nil)).put (cSub gCurP) (Arena.front mAddrs .nil)
  have hSetup1Exec : (scSeq [scCopy cInGuards (cSub gCurG), scCopy cInMarkers (cSub gCurP)]).exec s =
      some s1 := by
    have hM1 : (s.put (cSub gCurG) (Arena.front gAddrs .nil)).reg cInMarkers = Arena.front mAddrs .nil := by
      rw [show (s.put (cSub gCurG) _).reg cInMarkers = s.reg cInMarkers from
        Function.update_of_ne (cSub_ne_cReg gCurG 1).symm ..]
      exact hM.1
    simp [scSeq, Script.exec, scCopy_exec, hG.1, hM1, s1]
  have hSetup1 := (scSeq [scCopy cInGuards (cSub gCurG), scCopy cInMarkers (cSub gCurP)]).sound cGuard hSetup1Exec
  have hSetup1Cost : (scSeq [scCopy cInGuards (cSub gCurG), scCopy cInMarkers (cSub gCurP)]).cost = 4 := rfl
  have hs1Extra : ∀ j : Fin 10, s1.reg (cReg j) = s.reg (cReg j) := by
    intro j
    change Function.update (Function.update s.reg (cSub gCurG) _) (cSub gCurP) _ (cReg j) = s.reg (cReg j)
    rw [Function.update_of_ne (cSub_ne_cReg gCurP j).symm, Function.update_of_ne (cSub_ne_cReg gCurG j).symm]
  have hs1CurG : s1.base.reg gCurG = Arena.front gAddrs .nil := by
    change Function.update (Function.update s.reg (cSub gCurG) _) (cSub gCurP) _ (cSub gCurG) = _
    have hne : cSub gCurG ≠ cSub gCurP := fun h => gReg_ne (by decide : (0 : Fin 16) ≠ 1) (Fin.castAdd_inj.mp h)
    rw [Function.update_of_ne hne, Function.update_self]
  have hs1CurP : s1.base.reg gCurP = Arena.front mAddrs .nil := by
    change Function.update _ (cSub gCurP) _ (cSub gCurP) = _
    exact Function.update_self ..
  obtain ⟨u2, savedRows, free1Rows, savedAddrs, free1Addrs, hPass1Base,
    hHeap1, hDisjSF1, hDisjSFr, hDisjF1Fr,
    hSavedCells, hSavedKeys, hSavedNd, hSavedCard, hSavedLe,
    hFree1Cells, hFree1Keys, hFree1Nd, hFree1Card, hFree1Le,
    hu2Hit, hu2Free, _, _⟩ :=
    guardScanRoutine_runs frame frame G gAddrs markers mAddrs s1.base
      hHeap (HeapSub.refl frame) hG.2 hM.2 hs1CurG hs1CurP
  have hPass1 := Routine.bank_runs guardScanRoutine s1.extra hPass1Base
  rw [Store.extend_base] at hPass1
  let s2 := u2.extend s1.extra
  have hs2Extra : ∀ j : Fin 10, s2.reg (cReg j) = s.reg (cReg j) := by
    intro j
    have : s2.reg (cReg j) = s1.reg (cReg j) := by simp [s2, Store.extend, Store.extra]
    exact this.trans (hs1Extra j)
  let s3 := (s2.put cOutSaved (Arena.front savedAddrs .nil)).put cFree1 (Arena.front free1Addrs .nil)
  have hSave1Exec : (scSeq [scCopy (cSub gHitHead) cOutSaved, scCopy (cSub gFreeHead) cFree1]).exec s2 =
      some s3 := by
    have hH2 : s2.reg (cSub gHitHead) = Arena.front savedAddrs .nil := by
      simpa [s2, Store.extend] using hu2Hit
    have hF2 : (s2.put cOutSaved (Arena.front savedAddrs .nil)).reg (cSub gFreeHead) =
        Arena.front free1Addrs .nil := by
      rw [show (s2.put cOutSaved _).reg (cSub gFreeHead) = s2.reg (cSub gFreeHead) from
        Function.update_of_ne (cSub_ne_cReg gFreeHead 4) ..]
      simpa [s2, Store.extend] using hu2Free
    simp [scSeq, Script.exec, scCopy_exec, hH2, hF2, s3]
  have hSave1 := (scSeq [scCopy (cSub gHitHead) cOutSaved, scCopy (cSub gFreeHead) cFree1]).sound cGuard hSave1Exec
  have hSave1Cost : (scSeq [scCopy (cSub gHitHead) cOutSaved, scCopy (cSub gFreeHead) cFree1]).cost = 4 := rfl
  have hs3Heap : s3.heap = savedRows ∪ free1Rows ∪ frame := hHeap1
  have hs3Size : s3.size = s.size + savedRows.keys.card + free1Rows.keys.card := by
    rw [Store.size, hs3Heap, heap_union_card (heapDisj_union_left hDisjSFr hDisjF1Fr),
      heap_union_card hDisjSF1, Store.size, hHeap]
    omega
  have hFree1Sub : HeapSub free1Rows s3.heap := by
    rw [hs3Heap]
    exact (heapSub_union_right hDisjSF1).trans (heapSub_union_left _ _)
  obtain ⟨s4, hSweep1, hs4HeapRaw, hs4Keep⟩ :=
    sweepListRoutine_runs 2 cFree1 s3 free1Addrs hFree1Nd (hFree1Cells.spine hFree1Sub)
      (by simp [s3, Store.put])
  have hs4Heap : s4.heap = savedRows ∪ frame := by
    have hReorg : s3.heap = free1Rows ∪ (savedRows ∪ frame) := by
      rw [hs3Heap, heap_union_comm hDisjSF1, heap_union_assoc]
    rw [hs4HeapRaw, hReorg]
    exact clearedRows_union_left hFree1Keys (heapDisj_union_right (heapDisj_symm hDisjSF1) hDisjF1Fr)
  have hRun := Routine.seq_runs cGuard hSetup1.1
    (Routine.seq_runs cGuard hPass1 (Routine.seq_runs cGuard hSave1.1 hSweep1))
  have hFree1AddrsLen : free1Addrs.length ≤ markers.length := by
    rw [hFree1Cells.length_eq]; exact symGuardScan_free_length_le G markers
  have hs1BaseSize : s1.base.size = s.size := rfl
  have hs2Size : s2.size = s.size + savedRows.keys.card + free1Rows.keys.card := hs3Size
  have hPres : ∀ j : Fin 4, s4.reg (cReg ⟨j.val, by omega⟩) = s.reg (cReg ⟨j.val, by omega⟩) := by
    intro j
    rw [hs4Keep ⟨j.val, by omega⟩]
    change Function.update (Function.update s2.reg cOutSaved _) cFree1 _ _ = _
    rw [Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)),
      Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]
    exact hs2Extra ⟨j.val, by omega⟩
  refine ⟨s4, savedRows, savedAddrs, ?_, hs4Heap, hDisjSFr, hSavedCells,
    hSavedKeys, hSavedNd, hSavedCard, hSavedLe,
    by rw [hs4Keep 4]; simp [s3, Store.put],
    hPres 0, hPres 1, hPres 2, hPres 3⟩
  refine hRun.mono ?_ ?_
  · rw [hSetup1Cost, hSave1Cost]; omega
  · simp only [hs1BaseSize, hs2Size, hs3Size]; omega

private theorem createPass2_runs
    (frame savedRows : HeapFrame.Rows 10)
    (saved : List SymCutGuard) (savedAddrs : List ℕ)
    (vertices : List TaggedPoint) (vAddrs : List ℕ)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = savedRows ∪ frame)
    (hDisjSFr : savedRows.Disjoint frame)
    (hSaved : GuardCells frame savedRows saved savedAddrs)
    (hV : PtCells frame frame vertices vAddrs)
    (hrSaved : s.reg cOutSaved = Arena.front savedAddrs .nil)
    (hrV : s.reg cInVertices = Arena.front vAddrs .nil) :
    let uncovered := symGuardScan saved vertices
    ∃ t uncovRows uncovAddrs,
      createPass2.Runs s t
        ((saved.length + vertices.length + 1) * guardScanUnitClock + 4 * saved.length + 17)
        (s.size + saved.length + vertices.length) ∧
      t.heap = uncovRows ∪ (savedRows ∪ frame) ∧
      uncovRows.Disjoint (savedRows ∪ frame) ∧
      PtCells frame uncovRows uncovered.2 uncovAddrs ∧
      uncovRows.keys = uncovAddrs.toFinset ∧ uncovAddrs.Nodup ∧
      uncovRows.keys.card = uncovered.2.length ∧ uncovRows.keys.card ≤ vertices.length ∧
      t.reg cUncov = Arena.front uncovAddrs .nil ∧
      t.reg cOutSaved = s.reg cOutSaved ∧
      t.reg cInGuards = s.reg cInGuards ∧
      t.reg cInMarkers = s.reg cInMarkers ∧
      t.reg cInVertices = s.reg cInVertices ∧
      t.reg cInGaps = s.reg cInGaps := by
  let uncovered := symGuardScan saved vertices
  let frame2 := savedRows ∪ frame
  let s5 := (s.put (cSub gCurG) (Arena.front savedAddrs .nil)).put (cSub gCurP) (Arena.front vAddrs .nil)
  have hSetup2Exec : (scSeq [scCopy cOutSaved (cSub gCurG), scCopy cInVertices (cSub gCurP)]).exec s =
      some s5 := by
    have hV4 : (s.put (cSub gCurG) (Arena.front savedAddrs .nil)).reg cInVertices = Arena.front vAddrs .nil := by
      rw [show (s.put (cSub gCurG) _).reg cInVertices = s.reg cInVertices from
        Function.update_of_ne (cSub_ne_cReg gCurG 2).symm ..]
      exact hrV
    simp [scSeq, Script.exec, scCopy_exec, hrSaved, hV4, s5]
  have hSetup2 := (scSeq [scCopy cOutSaved (cSub gCurG), scCopy cInVertices (cSub gCurP)]).sound cGuard hSetup2Exec
  have hSetup2Cost : (scSeq [scCopy cOutSaved (cSub gCurG), scCopy cInVertices (cSub gCurP)]).cost = 4 := rfl
  have hs5Extra : ∀ j : Fin 10, s5.reg (cReg j) = s.reg (cReg j) := by
    intro j
    change Function.update (Function.update s.reg (cSub gCurG) _) (cSub gCurP) _ (cReg j) = s.reg (cReg j)
    rw [Function.update_of_ne (cSub_ne_cReg gCurP j).symm, Function.update_of_ne (cSub_ne_cReg gCurG j).symm]
  have hs5CurG : s5.base.reg gCurG = Arena.front savedAddrs .nil := by
    change Function.update (Function.update s.reg (cSub gCurG) _) (cSub gCurP) _ (cSub gCurG) = _
    have hne : cSub gCurG ≠ cSub gCurP := fun h => gReg_ne (by decide : (0 : Fin 16) ≠ 1) (Fin.castAdd_inj.mp h)
    rw [Function.update_of_ne hne, Function.update_self]
  have hs5CurP : s5.base.reg gCurP = Arena.front vAddrs .nil := by
    change Function.update _ (cSub gCurP) _ (cSub gCurP) = _
    exact Function.update_self ..
  have hpBase2 : HeapSub frame frame2 := heapSub_union_right hDisjSFr
  have hSaved2 : GuardCells frame frame2 saved savedAddrs :=
    hSaved.mono (HeapSub.refl frame) (heapSub_union_left savedRows frame)
  have hVert2 : PtCells frame frame2 vertices vAddrs :=
    hV.mono (HeapSub.refl frame) hpBase2
  obtain ⟨u6, hit2Rows, uncovRows, hit2Addrs, uncovAddrs, hPass2Base,
    hHeap2, hDisjH2U, hDisjH2F2, hDisjUF2,
    hHit2Cells, hHit2Keys, hHit2Nd, hHit2Card, hHit2Le,
    hUncovCells, hUncovKeys, hUncovNd, hUncovCard, hUncovLe,
    hu6Hit, hu6Free, _, _⟩ :=
    guardScanRoutine_runs frame frame2 saved savedAddrs vertices vAddrs s5.base
      hHeap hpBase2 hSaved2 hVert2 hs5CurG hs5CurP
  have hPass2 := Routine.bank_runs guardScanRoutine s5.extra hPass2Base
  rw [Store.extend_base] at hPass2
  let s6 := u6.extend s5.extra
  have hs6Extra : ∀ j : Fin 10, s6.reg (cReg j) = s.reg (cReg j) := by
    intro j
    have : s6.reg (cReg j) = s5.reg (cReg j) := by simp [s6, Store.extend, Store.extra]
    exact this.trans (hs5Extra j)
  let s7 := (s6.put cHit2 (Arena.front hit2Addrs .nil)).put cUncov (Arena.front uncovAddrs .nil)
  have hSave2Exec : (scSeq [scCopy (cSub gHitHead) cHit2, scCopy (cSub gFreeHead) cUncov]).exec s6 =
      some s7 := by
    have hH6 : s6.reg (cSub gHitHead) = Arena.front hit2Addrs .nil := by
      simpa [s6, Store.extend] using hu6Hit
    have hF6 : (s6.put cHit2 (Arena.front hit2Addrs .nil)).reg (cSub gFreeHead) =
        Arena.front uncovAddrs .nil := by
      rw [show (s6.put cHit2 _).reg (cSub gFreeHead) = s6.reg (cSub gFreeHead) from
        Function.update_of_ne (cSub_ne_cReg gFreeHead 7) ..]
      simpa [s6, Store.extend] using hu6Free
    simp [scSeq, Script.exec, scCopy_exec, hH6, hF6, s7]
  have hSave2 := (scSeq [scCopy (cSub gHitHead) cHit2, scCopy (cSub gFreeHead) cUncov]).sound cGuard hSave2Exec
  have hSave2Cost : (scSeq [scCopy (cSub gHitHead) cHit2, scCopy (cSub gFreeHead) cUncov]).cost = 4 := rfl
  have hs7Heap : s7.heap = hit2Rows ∪ uncovRows ∪ frame2 := hHeap2
  have hs7Size : s7.size = s.size + hit2Rows.keys.card + uncovRows.keys.card := by
    rw [Store.size, hs7Heap, heap_union_card (heapDisj_union_left hDisjH2F2 hDisjUF2),
      heap_union_card hDisjH2U, Store.size, hHeap]
    dsimp only [frame2]
    omega
  have hHit2Sub : HeapSub hit2Rows s7.heap := by
    rw [hs7Heap]
    exact (heapSub_union_left _ _).trans (heapSub_union_left _ _)
  obtain ⟨s8, hSweep2, hs8HeapRaw, hs8Keep⟩ :=
    sweepListRoutine_runs 3 cHit2 s7 hit2Addrs hHit2Nd (hHit2Cells.spine hHit2Sub)
      (by simp [s7, Store.put])
  have hs8Heap : s8.heap = uncovRows ∪ frame2 := by
    have hReorg : s7.heap = hit2Rows ∪ (uncovRows ∪ frame2) := by
      rw [hs7Heap, heap_union_assoc]
    rw [hs8HeapRaw, hReorg]
    exact clearedRows_union_left hHit2Keys (heapDisj_union_right hDisjH2U hDisjH2F2)
  have hRun := Routine.seq_runs cGuard hSetup2.1
    (Routine.seq_runs cGuard hPass2 (Routine.seq_runs cGuard hSave2.1 hSweep2))
  have hHit2AddrsLen : hit2Addrs.length ≤ saved.length := by
    rw [hHit2Cells.length_eq]; exact symGuardScan_hit_length_le saved vertices
  have hs5BaseSize : s5.base.size = s.size := rfl
  have hs6Size : s6.size = s.size + hit2Rows.keys.card + uncovRows.keys.card := hs7Size
  have hPres : ∀ j : Fin 5, s8.reg (cReg ⟨j.val, by omega⟩) = s.reg (cReg ⟨j.val, by omega⟩) := by
    intro j
    rw [hs8Keep ⟨j.val, by omega⟩]
    change Function.update (Function.update s6.reg cHit2 _) cUncov _ _ = _
    rw [Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)),
      Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]
    exact hs6Extra ⟨j.val, by omega⟩
  refine ⟨s8, uncovRows, uncovAddrs, ?_, hs8Heap, hDisjUF2, hUncovCells,
    hUncovKeys, hUncovNd, hUncovCard, hUncovLe,
    by rw [hs8Keep 8]; simp [s7, Store.put],
    hPres 4, hPres 0, hPres 1, hPres 2, hPres 3⟩
  refine hRun.mono ?_ ?_
  · rw [hSetup2Cost, hSave2Cost]; omega
  · simp only [hs5BaseSize, hs6Size, hs7Size]; omega

private theorem createPass3_runs
    (frame savedRows uncovRows : HeapFrame.Rows 10)
    (gaps : List SymGap) (gapAddrs : List ℕ)
    (uncov : List TaggedPoint) (uncovAddrs : List ℕ)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = uncovRows ∪ (savedRows ∪ frame))
    (hDisjSFr : savedRows.Disjoint frame)
    (hDisjUF2 : uncovRows.Disjoint (savedRows ∪ frame))
    (hGaps : GapCells frame frame gaps gapAddrs)
    (hUncov : PtCells frame uncovRows uncov uncovAddrs)
    (hUncovKeys : uncovRows.keys = uncovAddrs.toFinset)
    (hUncovNd : uncovAddrs.Nodup)
    (hrGaps : s.reg cInGaps = Arena.front gapAddrs .nil)
    (hrUncov : s.reg cUncov = Arena.front uncovAddrs .nil) :
    let fresh := symGapScan gaps uncov
    ∃ t freshRows freshAddrs,
      createPass3.Runs s t
        ((gaps.length + uncov.length + 1) * gapScanUnitClock + 4 * uncov.length + 14)
        (s.size + gaps.length) ∧
      t.heap = savedRows ∪ freshRows ∪ frame ∧
      savedRows.Disjoint freshRows ∧ freshRows.Disjoint frame ∧
      ShortcutCells frame freshRows fresh freshAddrs ∧
      freshRows.keys = freshAddrs.toFinset ∧ freshAddrs.Nodup ∧
      freshRows.keys.card = fresh.length ∧ freshRows.keys.card ≤ gaps.length ∧
      t.reg cOutFresh = Arena.front freshAddrs .nil ∧
      t.reg cOutSaved = s.reg cOutSaved ∧
      t.reg cInGuards = s.reg cInGuards ∧
      t.reg cInMarkers = s.reg cInMarkers ∧
      t.reg cInVertices = s.reg cInVertices ∧
      t.reg cInGaps = s.reg cInGaps := by
  let fresh := symGapScan gaps uncov
  let frame2 := savedRows ∪ frame
  let frame3 := uncovRows ∪ frame2
  let s9 := (s.put (cSub pCurGap) (Arena.front gapAddrs .nil)).put (cSub pCurV) (Arena.front uncovAddrs .nil)
  have hSetup3Exec : (scSeq [scCopy cInGaps (cSub pCurGap), scCopy cUncov (cSub pCurV)]).exec s =
      some s9 := by
    have hU8 : (s.put (cSub pCurGap) (Arena.front gapAddrs .nil)).reg cUncov = Arena.front uncovAddrs .nil := by
      rw [show (s.put (cSub pCurGap) _).reg cUncov = s.reg cUncov from
        Function.update_of_ne (cSub_ne_cReg pCurGap 8).symm ..]
      exact hrUncov
    simp [scSeq, Script.exec, scCopy_exec, hrGaps, hU8, s9]
  have hSetup3 := (scSeq [scCopy cInGaps (cSub pCurGap), scCopy cUncov (cSub pCurV)]).sound cGuard hSetup3Exec
  have hSetup3Cost : (scSeq [scCopy cInGaps (cSub pCurGap), scCopy cUncov (cSub pCurV)]).cost = 4 := rfl
  have hs9Extra : ∀ j : Fin 10, s9.reg (cReg j) = s.reg (cReg j) := by
    intro j
    change Function.update (Function.update s.reg (cSub pCurGap) _) (cSub pCurV) _ (cReg j) = s.reg (cReg j)
    rw [Function.update_of_ne (cSub_ne_cReg pCurV j).symm, Function.update_of_ne (cSub_ne_cReg pCurGap j).symm]
  have hs9CurGap : s9.base.reg pCurGap = Arena.front gapAddrs .nil := by
    change Function.update (Function.update s.reg (cSub pCurGap) _) (cSub pCurV) _ (cSub pCurGap) = _
    have hne : cSub pCurGap ≠ cSub pCurV := fun h => pReg_ne (by decide : (0 : Fin 16) ≠ 1) (Fin.castAdd_inj.mp h)
    rw [Function.update_of_ne hne, Function.update_self]
  have hs9CurV : s9.base.reg pCurV = Arena.front uncovAddrs .nil := by
    change Function.update _ (cSub pCurV) _ (cSub pCurV) = _
    exact Function.update_self ..
  have hpBase3 : HeapSub frame frame3 := (heapSub_union_right hDisjSFr).trans (heapSub_union_right hDisjUF2)
  have hGaps3 : GapCells frame frame3 gaps gapAddrs :=
    hGaps.mono (HeapSub.refl frame) hpBase3
  have hUncov3 : PtCells frame frame3 uncov uncovAddrs :=
    hUncov.mono (HeapSub.refl frame) (heapSub_union_left uncovRows frame2)
  obtain ⟨u10, freshRows, freshAddrs, hPass3Base,
    hHeap3, hDisjFrF3, hFreshCells, hFreshKeys, hFreshNd, hFreshCard, hFreshLe, hu10Out, _⟩ :=
    gapScanRoutine_runs frame frame3 gaps gapAddrs uncov uncovAddrs s9.base
      hHeap hpBase3 hGaps3 hUncov3 hs9CurGap hs9CurV
  have hPass3 := Routine.bank_runs gapScanRoutine s9.extra hPass3Base
  rw [Store.extend_base] at hPass3
  let s10 := u10.extend s9.extra
  have hs10Extra : ∀ j : Fin 10, s10.reg (cReg j) = s.reg (cReg j) := by
    intro j
    have : s10.reg (cReg j) = s9.reg (cReg j) := by simp [s10, Store.extend, Store.extra]
    exact this.trans (hs9Extra j)
  let s11 := s10.put cOutFresh (Arena.front freshAddrs .nil)
  have hSave3Exec : (scCopy (cSub pOutHead) cOutFresh).exec s10 = some s11 := by
    have hO10 : s10.reg (cSub pOutHead) = Arena.front freshAddrs .nil := by
      simpa [s10, Store.extend] using hu10Out
    simp [scCopy_exec, hO10, s11]
  have hSave3 := (scCopy (cSub pOutHead) cOutFresh).sound cGuard hSave3Exec
  have hSave3Cost : (scCopy (cSub pOutHead) cOutFresh).cost = 1 := rfl
  have hs11Heap : s11.heap = freshRows ∪ (uncovRows ∪ frame2) := hHeap3
  have hDisjFrU : freshRows.Disjoint uncovRows := fun i hf hu =>
    hDisjFrF3 i hf (Finmap.mem_union.mpr (.inl hu))
  have hDisjFrS : freshRows.Disjoint savedRows := fun i hf hs_ =>
    hDisjFrF3 i hf (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hs_))))
  have hDisjFrFrame : freshRows.Disjoint frame := fun i hf hfr =>
    hDisjFrF3 i hf (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hfr))))
  have hs11Size : s11.size = s.size + freshRows.keys.card := by
    rw [Store.size, hs11Heap, heap_union_card hDisjFrF3, Store.size, hHeap]
    dsimp only [frame3, frame2]
    omega
  have hUncovSub11 : HeapSub uncovRows s11.heap := by
    rw [hs11Heap]
    exact (heapSub_union_left uncovRows frame2).trans (heapSub_union_right hDisjFrF3)
  have hs11Uncov : s11.reg cUncov = Arena.front uncovAddrs .nil := by
    have : s11.reg cUncov = s10.reg cUncov := by simp [s11, Store.put]
    rw [this, hs10Extra 8]
    exact hrUncov
  obtain ⟨t, hSweep3, htHeapRaw, htKeep⟩ :=
    sweepListRoutine_runs 2 cUncov s11 uncovAddrs hUncovNd (hUncov.spine hUncovSub11) hs11Uncov
  have htHeap : t.heap = savedRows ∪ freshRows ∪ frame := by
    have hReorg : s11.heap = uncovRows ∪ (freshRows ∪ frame2) := by
      rw [hs11Heap, ← heap_union_assoc, heap_union_comm hDisjFrU, heap_union_assoc]
    rw [htHeapRaw, hReorg,
      clearedRows_union_left hUncovKeys (heapDisj_union_right (heapDisj_symm hDisjFrU) hDisjUF2)]
    rw [← heap_union_assoc, heap_union_comm hDisjFrS]
  have hRun := Routine.seq_runs cGuard hSetup3.1
    (Routine.seq_runs cGuard hPass3 (Routine.seq_runs cGuard hSave3.1 hSweep3))
  have hUncovAddrsLen : uncovAddrs.length = uncov.length := hUncov.length_eq
  have hs9BaseSize : s9.base.size = s.size := rfl
  have hs10Size : s10.size = s.size + freshRows.keys.card := hs11Size
  have hPres : ∀ j : Fin 5, t.reg (cReg ⟨j.val, by omega⟩) = s.reg (cReg ⟨j.val, by omega⟩) := by
    intro j
    rw [htKeep ⟨j.val, by omega⟩]
    change Function.update s10.reg cOutFresh _ _ = _
    rw [Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]
    exact hs10Extra ⟨j.val, by omega⟩
  refine ⟨t, freshRows, freshAddrs, ?_, htHeap, heapDisj_symm hDisjFrS, hDisjFrFrame,
    hFreshCells, hFreshKeys, hFreshNd, hFreshCard, hFreshLe,
    by rw [htKeep 5]; simp [s11, Store.put],
    hPres 4, hPres 0, hPres 1, hPres 2, hPres 3⟩
  refine hRun.mono ?_ ?_
  · rw [hSetup3Cost, hSave3Cost, hUncovAddrsLen]; omega
  · simp only [hs9BaseSize, hs10Size, hs11Size]; omega

theorem createShortcutsRoutine_runs
    (frame : HeapFrame.Rows 10)
    (G : List SymCutGuard) (gAddrs : List ℕ)
    (markers : List TaggedPoint) (mAddrs : List ℕ)
    (vertices : List TaggedPoint) (vAddrs : List ℕ)
    (gaps : List SymGap) (gapAddrs : List ℕ)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = frame)
    (hG : SymGuardList frame (s.reg cInGuards) G gAddrs)
    (hM : SymPtList frame (s.reg cInMarkers) markers mAddrs)
    (hV : SymPtList frame (s.reg cInVertices) vertices vAddrs)
    (hGaps : SymGapList frame (s.reg cInGaps) gaps gapAddrs) :
    let sym := symCreate G markers vertices gaps
    ∃ t savedRows freshRows savedAddrs freshAddrs,
      createShortcutsRoutine.Runs s t
        ((G.length + markers.length + vertices.length + gaps.length + 1) *
          createShortcutsUnitClock)
        (s.size + 2 * G.length + markers.length + vertices.length + gaps.length) ∧
      t.heap = savedRows ∪ freshRows ∪ frame ∧
      savedRows.Disjoint freshRows ∧ savedRows.Disjoint frame ∧ freshRows.Disjoint frame ∧
      savedRows.keys = savedAddrs.toFinset ∧ savedAddrs.Nodup ∧
      savedRows.keys.card = sym.1.length ∧ savedRows.keys.card ≤ G.length ∧
      freshRows.keys = freshAddrs.toFinset ∧ freshAddrs.Nodup ∧
      freshRows.keys.card = sym.2.length ∧ freshRows.keys.card ≤ gaps.length ∧
      SymGuardList t.heap (t.reg cOutSaved) sym.1 savedAddrs ∧
      SymShortcutList t.heap (t.reg cOutFresh) sym.2 freshAddrs ∧
      t.reg cInGuards = s.reg cInGuards ∧
      t.reg cInMarkers = s.reg cInMarkers ∧
      t.reg cInVertices = s.reg cInVertices ∧
      t.reg cInGaps = s.reg cInGaps := by
  let linked := symGuardScan G markers
  let uncovered := symGuardScan linked.1 vertices
  let fresh := symGapScan gaps uncovered.2
  obtain ⟨s4, savedRows, savedAddrs, hP1, hs4Heap, hDisjSFr, hSavedCells,
    hSavedKeys, hSavedNd, hSavedCard, hSavedLe, hs4Saved,
    hs4InG, hs4InM, hs4InV, hs4InGaps⟩ :=
    createPass1_runs frame G gAddrs markers mAddrs s hHeap hG hM
  obtain ⟨s8, uncovRows, uncovAddrs, hP2, hs8Heap, hDisjUF2, hUncovCells,
    hUncovKeys, hUncovNd, hUncovCard, hUncovLe, hs8Uncov, hs8Saved,
    hs8InG, hs8InM, hs8InV, hs8InGaps⟩ :=
    createPass2_runs frame savedRows linked.1 savedAddrs vertices vAddrs s4
      hs4Heap hDisjSFr hSavedCells hV.2 hs4Saved (hs4InV.trans hV.1)
  obtain ⟨t, freshRows, freshAddrs, hP3, htHeap, hDisjSF, hDisjFFr, hFreshCells,
    hFreshKeys, hFreshNd, hFreshCard, hFreshLe, htFresh, htSaved,
    htInG, htInM, htInV, htInGaps⟩ :=
    createPass3_runs frame savedRows uncovRows gaps gapAddrs uncovered.2 uncovAddrs s8
      hs8Heap hDisjSFr hDisjUF2 hGaps.2 hUncovCells hUncovKeys hUncovNd
      (hs8InGaps.trans (hs4InGaps.trans hGaps.1)) hs8Uncov
  have hWhole := Routine.seq_runs cGuard hP1 (Routine.seq_runs cGuard hP2 hP3)
  have hs4Size : s4.size = s.size + savedRows.keys.card := by
    rw [Store.size, hs4Heap, heap_union_card hDisjSFr, Store.size, hHeap]; omega
  have hs8Size : s8.size = s.size + savedRows.keys.card + uncovRows.keys.card := by
    rw [Store.size, hs8Heap, heap_union_card hDisjUF2, heap_union_card hDisjSFr, Store.size, hHeap]
    omega
  have hSavedLenLe : linked.1.length ≤ G.length := symGuardScan_hit_length_le G markers
  have hUncovLenLe : uncovered.2.length ≤ vertices.length := symGuardScan_free_length_le linked.1 vertices
  have hFrameSubT : HeapSub frame t.heap := by
    rw [htHeap]
    exact heapSub_union_right (heapDisj_union_left hDisjSFr hDisjFFr)
  have hSavedSubT : HeapSub savedRows t.heap := by
    rw [htHeap]
    exact (heapSub_union_left savedRows freshRows).trans (heapSub_union_left _ frame)
  have hFreshSubT : HeapSub freshRows t.heap := by
    rw [htHeap]
    exact (heapSub_union_right hDisjSF).trans (heapSub_union_left _ frame)
  have hSymSaved : SymGuardList t.heap (t.reg cOutSaved) linked.1 savedAddrs :=
    ⟨htSaved.trans (hs8Saved.trans hs4Saved), hSavedCells.mono hFrameSubT hSavedSubT⟩
  have hSymFresh : SymShortcutList t.heap (t.reg cOutFresh) fresh freshAddrs :=
    ⟨htFresh, hFreshCells.mono hFrameSubT hFreshSubT⟩
  refine ⟨t, savedRows, freshRows, savedAddrs, freshAddrs, ?_,
    htHeap, hDisjSF, hDisjSFr, hDisjFFr,
    hSavedKeys, hSavedNd, hSavedCard, hSavedLe,
    hFreshKeys, hFreshNd, hFreshCard, hFreshLe,
    hSymSaved, hSymFresh,
    htInG.trans (hs8InG.trans hs4InG),
    htInM.trans (hs8InM.trans hs4InM),
    htInV.trans (hs8InV.trans hs4InV),
    htInGaps.trans (hs8InGaps.trans hs4InGaps)⟩
  refine hWhole.mono ?_ ?_
  · let N := G.length + markers.length + vertices.length + gaps.length + 1
    have h1 : (G.length + markers.length + 1) * guardScanUnitClock ≤ N * guardScanUnitClock :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (linked.1.length + vertices.length + 1) * guardScanUnitClock ≤ N * guardScanUnitClock :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (gaps.length + uncovered.2.length + 1) * gapScanUnitClock ≤ N * gapScanUnitClock :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 4 * markers.length + 4 * linked.1.length + 4 * uncovered.2.length + 50 ≤ N * 100 := by
      omega
    have hTot : N * guardScanUnitClock + N * guardScanUnitClock + N * gapScanUnitClock + N * 100 =
        N * createShortcutsUnitClock := by
      unfold createShortcutsUnitClock
      ring
    change _ ≤ N * createShortcutsUnitClock
    omega
  · rw [hs4Size, hs8Size]
    omega

/-- End-to-end physical and geometric soundness of the 3-pass `createShortcutsRoutine`:
combining `createShortcutsRoutine_runs` (with exact heap ownership, zero leaked intermediate rows
via hardware `.release`, linear work in `symCmpXClock`, and linear peak space) with `symCreate_sound`
(connecting via `CreateShortcuts.create_by_runs` to `MarkerGap.renewed`, effectiveness, locality,
pairwise disjoint extents, frontier preservation, `Four`, and `Sources` on `∀ᶠ t in levels`). -/
theorem createShortcutsRoutine_sound
    (U : Finset Point)
    (frame : HeapFrame.Rows 10)
    (G : List SymCutGuard) (gAddrs : List ℕ)
    (markers : List TaggedPoint) (mAddrs : List ℕ)
    (vertices : List TaggedPoint) (vAddrs : List ℕ)
    (gaps : List SymGap) (gapAddrs : List ℕ)
    (hGPool : ∀ g ∈ G, ∀ p ∈ g.points, p ∈ activePool U)
    (hMPool : ∀ p ∈ markers, p ∈ activePool U)
    (hVPool : ∀ p ∈ vertices, p ∈ activePool U)
    (hGapsPool : ∀ g ∈ gaps, ∀ p ∈ g.points, p ∈ activePool U)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = frame)
    (hG : SymGuardList frame (s.reg cInGuards) G gAddrs)
    (hM : SymPtList frame (s.reg cInMarkers) markers mAddrs)
    (hV : SymPtList frame (s.reg cInVertices) vertices vAddrs)
    (hGaps : SymGapList frame (s.reg cInGaps) gaps gapAddrs) :
    let sym := symCreate G markers vertices gaps
    (∃ t savedRows freshRows savedAddrs freshAddrs,
      createShortcutsRoutine.Runs s t
        ((G.length + markers.length + vertices.length + gaps.length + 1) *
          createShortcutsUnitClock)
        (s.size + 2 * G.length + markers.length + vertices.length + gaps.length) ∧
      t.heap = savedRows ∪ freshRows ∪ frame ∧
      savedRows.Disjoint freshRows ∧ savedRows.Disjoint frame ∧ freshRows.Disjoint frame ∧
      savedRows.keys = savedAddrs.toFinset ∧ savedAddrs.Nodup ∧
      savedRows.keys.card = sym.1.length ∧ savedRows.keys.card ≤ G.length ∧
      freshRows.keys = freshAddrs.toFinset ∧ freshAddrs.Nodup ∧
      freshRows.keys.card = sym.2.length ∧ freshRows.keys.card ≤ gaps.length ∧
      SymGuardList t.heap (t.reg cOutSaved) sym.1 savedAddrs ∧
      SymShortcutList t.heap (t.reg cOutFresh) sym.2 freshAddrs) ∧
    (∀ᶠ t_param in levels,
      ∀ {S T : Finset Point} {H : Finset Shortcut}
        (G_eval : List Overlay.CutGuard) (gaps_eval : List (MarkerGap S T H)),
      (∀ g ∈ G, g.denominatorsNeZero t_param) →
      (∀ g ∈ gaps, g.denominatorsNeZero t_param) →
      List.Forall₂ (fun g cg => g.Matches t_param cg) G G_eval →
      gaps.map (·.eval t_param) = gaps_eval.map (fun m => (m.lo.1, m.hi.1)) →
      CreateShortcuts.Extents T H G_eval →
      ShortcutGuardScan.Increasing (markers.map (·.eval t_param)) →
      (vertices.map (·.eval t_param)).Pairwise (fun p q => p.1 < q.1) →
      gaps_eval.Pairwise (fun l r => l.hi.1 ≤ r.lo.1) →
      (∀ m ∈ gaps_eval, m.lo.1 ≤ m.hi.1) →
      (∀ m ∈ gaps_eval,
        MarkerGap.cutRun ((vertices.map (·.eval t_param)).filter
          (CreateShortcuts.eligibleAt m (MarkerGap.guarded T H (markers.map (·.eval t_param)).toFinset))) =
        m.guardedCut (MarkerGap.guarded T H (markers.map (·.eval t_param)).toFinset)) →
      (∀ s ∈ H, s.effective T ∧ s.Local (upperClosure S) (upperClosure T)) →
      (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) →
      (∀ m ∈ gaps_eval, ∀ q ∈ markers.map (·.eval t_param), q.1 ∉ m.slab) →
      let o := CreateShortcuts.create G_eval (markers.map (·.eval t_param))
        (vertices.map (·.eval t_param)) (gaps_eval.map fun m => (m.lo.1, m.hi.1))
      let E := (markers.map (·.eval t_param)).toFinset
      List.Forall₂ (fun g cg => g.Matches t_param cg) sym.1 o.saved ∧
      List.Forall₂ (fun (sc : SymShortcut) (c : Shortcut) =>
        c.left = sc.left.eval t_param ∧ c.right = sc.right.eval t_param) sym.2 o.newCuts ∧
      symCreateFamily t_param sym = o.family ∧
      o.family = MarkerGap.renewed gaps_eval.toFinset E ∧
      (∀ k ∈ o.family, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
      (o.family : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) ∧
      (∀ p ∈ E, p ∈ frontier (clippedRegion (upperClosure T) H) →
        p ∈ frontier (clippedRegion (upperClosure T) o.family)) ∧
      (MarkerGap.Covers gaps_eval.toFinset E → CreateShortcuts.Four T o.family E) ∧
      CreateShortcuts.Sources o G_eval gaps_eval E) := by
  refine ⟨?_, symCreate_sound U G markers vertices gaps hGPool hMPool hVPool hGapsPool⟩
  obtain ⟨t, savedRows, freshRows, savedAddrs, freshAddrs, hRun, hHeapT,
    hDSF, hDSFr, hDFFr, hSK, hSNd, hSC, hSLe, hFK, hFNd, hFC, hFLe,
    hSymS, hSymF, _, _, _, _⟩ :=
    createShortcutsRoutine_runs frame G gAddrs markers mAddrs vertices vAddrs gaps gapAddrs
      s hHeap hG hM hV hGaps
  exact ⟨t, savedRows, freshRows, savedAddrs, freshAddrs, hRun, hHeapT,
    hDSF, hDSFr, hDFFr, hSK, hSNd, hSC, hSLe, hFK, hFNd, hFC, hFLe, hSymS, hSymF⟩


end DCH.Unified.Merger.SymbolicCreate

end
end
