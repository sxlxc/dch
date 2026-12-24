module

public import DCH.Unified.Merger.PerturbCmp
public import DCH.Merger.Search
import DCH.Machine.RegisterMap
import Mathlib.Tactic

@[expose] public section
noncomputable section

open Filter DCH DCH.PointerMachine DCH.Merger
open DCH.Unified.Merger.PerturbCmp
open DCH.Perturb (HasSign)
open DCH.Perturb.Sparse.Physical (encode)
open scoped Classical

namespace DCH.Unified.Merger.SymbolicBridgeSearch

abbrev TaggedPoint := PerturbCmp.TaggedPoint
abbrev Params := PerturbCmp.Params

structure SymNeighbors where
  prev : Option TaggedPoint
  point : TaggedPoint
  next : Option TaggedPoint

def SymNeighbors.eval (n : SymNeighbors) (t : Params) : DCH.Merger.Neighbors :=
  ⟨n.prev.map (·.eval t), n.point.eval t, n.next.map (·.eval t)⟩

def SymNeighbors.points (n : SymNeighbors) : List TaggedPoint :=
  n.prev.toList ++ [n.point] ++ n.next.toList

inductive SymSep where
  | point : TaggedPoint → ℕ → SymSep
  | meet : TaggedPoint → TaggedPoint → TaggedPoint → TaggedPoint →
      ℕ → ℕ → ℕ → ℕ → SymSep

def SymSep.points : SymSep → List TaggedPoint
  | .point p _ => [p]
  | .meet a b c d _ _ _ _ => [a, b, c, d]

def SymSep.evalX (z : SymSep) (t : Params) : ℝ :=
  match z with
  | .point p _ => (p.eval t).1
  | .meet a b c d _ _ _ _ => (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).1 /
      (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2

def SymSep.denomNeZero (z : SymSep) (t : Params) : Prop :=
  match z with
  | .point _ _ => True
  | .meet a b c d _ _ _ _ => (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2 ≠ 0

def moveCode : BridgeMove → ℝ
  | .found => 0
  | .leftPrev => 1
  | .leftNext => 2
  | .rightPrev => 3
  | .rightNext => 4

def orientResult (a b c : TaggedPoint) : Bool :=
  decidePred polyOrient ![a, b, c] == .gt

def shadowResult (v q p u : TaggedPoint) (z : SymSep) : Bool :=
  match z with
  | .point zp _ => decidePred polyRayShadow ![v, q, p, u, zp] != .gt
  | .meet a b c d _ _ _ _ => decidePred polyMeetCmpX ![p, u, v, q, a, b, c, d] != .gt

def directionSym (U V : SymNeighbors) (z : SymSep) : BridgeMove :=
  if ∃ l, U.prev = some l ∧ orientResult l U.point V.point then .leftPrev
  else if ∃ r, V.next = some r ∧ orientResult U.point V.point r then .rightNext
  else if ∃ u, U.next = some u ∧ orientResult U.point V.point u then
    if ∃ v, V.prev = some v ∧ orientResult U.point V.point v then
      match U.next, V.prev with
      | some u, some v => if shadowResult v V.point U.point u z then .leftNext else .rightPrev
      | _, _ => .found
    else .leftNext
  else if ∃ v, V.prev = some v ∧ orientResult U.point V.point v then .rightPrev
  else .found

def TaggedPointRow (heap : Finmap (fun _ : ℕ => Fin 10 → Word)) (addr : ℕ)
    (p : TaggedPoint) : Prop :=
  ∃ row, heap.lookup addr = some row ∧ row 0 = .scalar p.pt.1 ∧
    row 1 = .scalar p.pt.2 ∧ row 2 = .scalar (p.tag.code : ℝ)

def SearchNodeRow (heap : Finmap (fun _ : ℕ => Fin 10 → Word)) (addr : ℕ)
    (p : TaggedPoint) : Prop :=
  ∃ (prev next : Option TaggedPoint) (prevAddr nextAddr : ℕ) (row : Fin 10 → Word),
    heap.lookup addr = some row ∧
    row 0 = .scalar p.pt.1 ∧
    row 1 = .scalar p.pt.2 ∧ row 2 = .scalar (p.tag.code : ℝ) ∧
    row 3 = (match prev with | none => .nil | some _ => .ptr prevAddr) ∧
    row 4 = (match next with | none => .nil | some _ => .ptr nextAddr) ∧
    (match prev with | none => True | some q => TaggedPointRow heap prevAddr q) ∧
    (match next with | none => True | some q => TaggedPointRow heap nextAddr q)

def SepRow (heap : Finmap (fun _ : ℕ => Fin 10 → Word)) (addr : ℕ) (z : SymSep) : Prop :=
  ∃ row, heap.lookup addr = some row ∧
    match z with
    | .point p zPt => row 0 = .scalar 0 ∧ row 1 = .ptr zPt ∧
        TaggedPointRow heap zPt p
    | .meet _a _b _c _d aPt bPt cPt dPt => row 0 = .scalar 1 ∧
        row 1 = .ptr aPt ∧ row 2 = .ptr bPt ∧ row 3 = .ptr cPt ∧ row 4 = .ptr dPt ∧
        TaggedPointRow heap aPt _a ∧ TaggedPointRow heap bPt _b ∧
        TaggedPointRow heap cPt _c ∧ TaggedPointRow heap dPt _d

def SymSepRow (heap : Finmap (fun _ : ℕ => Fin 10 → Word)) (addr : ℕ) (z : SymSep) : Prop :=
  match z with
  | .point zp zpAddr =>
      ∃ row, heap.lookup addr = some row ∧
        row 0 = .scalar 0 ∧ row 1 = .ptr zpAddr ∧ TaggedPointRow heap zpAddr zp
  | .meet a b c d aAddr bAddr cAddr dAddr =>
      ∃ row, heap.lookup addr = some row ∧
        row 0 = .scalar 1 ∧ row 1 = .ptr aAddr ∧ row 2 = .ptr bAddr ∧
        row 3 = .ptr cAddr ∧ row 4 = .ptr dAddr ∧
        TaggedPointRow heap aAddr a ∧ TaggedPointRow heap bAddr b ∧
        TaggedPointRow heap cAddr c ∧ TaggedPointRow heap dAddr d

private theorem sign_gt_iff_pos {o : Ordering} {x : ℝ} (h : HasSign o x) :
    (o == .gt) = true ↔ 0 < x := by
  cases o <;> simp [HasSign] at h ⊢ <;> try linarith

private theorem sign_ne_gt_iff_nonpos {o : Ordering} {x : ℝ} (h : HasSign o x) :
    (o != .gt) = true ↔ x ≤ 0 := by
  cases o <;> simp [HasSign] at h ⊢ <;> linarith

private theorem mul_nonpos_iff_pos_right {a b : ℝ} (hb : 0 < b) :
    a * b ≤ 0 ↔ a ≤ 0 := by
  constructor
  · intro h
    by_contra hn
    have hp : 0 < a := lt_of_not_ge hn
    have := mul_pos hp hb
    linarith
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hb)

theorem orient_aboveLeft (l U V : Point) (h₁ : l.1 < U.1) (h₂ : U.1 < V.1) :
    edgeSlope l U < edgeSlope U V ↔ 0 < orientReal l U V := by
  unfold edgeSlope orientReal
  have hp₁ : 0 < U.1 - l.1 := by linarith
  have hp₂ : 0 < V.1 - U.1 := by linarith
  field_simp
  constructor <;> intro h <;> nlinarith

theorem orient_belowRight_V (U V r : Point) (h₁ : U.1 < V.1) (h₂ : V.1 < r.1) :
    edgeSlope U V < edgeSlope V r ↔ 0 < orientReal U V r := by
  unfold edgeSlope orientReal
  have hp₁ : 0 < V.1 - U.1 := by linarith
  have hp₂ : 0 < r.1 - V.1 := by linarith
  field_simp
  constructor <;> intro h <;> nlinarith

theorem orient_belowRight_U (U V u : Point) (h₁ : U.1 < V.1) (h₂ : U.1 < u.1) :
    edgeSlope U V < edgeSlope U u ↔ 0 < orientReal U V u := by
  unfold edgeSlope orientReal
  have hp₁ : 0 < V.1 - U.1 := by linarith
  have hp₂ : 0 < u.1 - U.1 := by linarith
  field_simp
  constructor <;> intro h <;> nlinarith

theorem orient_aboveLeft_V (U V v : Point) (h₁ : U.1 < V.1) (h₂ : v.1 < V.1) :
    edgeSlope v V < edgeSlope U V ↔ 0 < orientReal U V v := by
  unfold edgeSlope orientReal
  have hp₁ : 0 < V.1 - U.1 := by linarith
  have hp₂ : 0 < V.1 - v.1 := by linarith
  field_simp
  constructor <;> intro h <;> nlinarith

theorem shadow_ray_iff (v V U u zp : Point) (h₁ : v.1 < V.1) (h₂ : U.1 < u.1) :
    edgeHeight v V zp.1 ≤ edgeHeight U u zp.1 ↔
      evalPoly polyRayShadow ![v, V, U, u, zp] ≤ 0 := by
  have hd₁ : V.1 - v.1 ≠ 0 := by linarith
  have hd₂ : u.1 - U.1 ≠ 0 := by linarith
  have he := eval_polyRayShadow ![v, V, U, u, zp] hd₁ hd₂
  have hp : 0 < ((V.1 - v.1) * (u.1 - U.1)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hd₁ hd₂)
  have hv : lineYAt v V zp.1 = edgeHeight v V zp.1 := by
    unfold lineYAt edgeHeight edgeSlope
    field_simp [hd₁]
  have hu : lineYAt U u zp.1 = edgeHeight U u zp.1 := by
    unfold lineYAt edgeHeight edgeSlope
    field_simp [hd₂]
  rw [show evalPoly polyRayShadow ![v, V, U, u, zp] =
      (edgeHeight v V zp.1 - edgeHeight U u zp.1) * ((V.1 - v.1) * (u.1 - U.1)) ^ 2 by
    simpa [Fin.isValue, hv, hu] using he]
  have hle : edgeHeight v V zp.1 ≤ edgeHeight U u zp.1 ↔
      edgeHeight v V zp.1 - edgeHeight U u zp.1 ≤ 0 := by
    constructor <;> intro h <;> linarith
  exact hle.trans (mul_nonpos_iff_pos_right hp).symm

theorem shadow_meet_iff (v V U u a b c d : Point) (h₁ : v.1 < V.1)
    (h₂ : U.1 < u.1) (hs : edgeSlope v V < edgeSlope U u)
    (hden : (homMeet a b c d).2.2 ≠ 0) :
    edgeHeight v V ((homMeet a b c d).1 / (homMeet a b c d).2.2) ≤
      edgeHeight U u ((homMeet a b c d).1 / (homMeet a b c d).2.2) ↔
      evalPoly polyMeetCmpX ![U, u, v, V, a, b, c, d] ≤ 0 := by
  have hdenUV : (homMeet U u v V).2.2 < 0 := by
    have hs' : (V.2 - v.2) * (u.1 - U.1) < (u.2 - U.2) * (V.1 - v.1) := by
      have h₁' : 0 < V.1 - v.1 := by linarith
      have h₂' : 0 < u.1 - U.1 := by linarith
      unfold edgeSlope at hs
      field_simp at hs ⊢
      nlinarith
    unfold homMeet homCross homLine
    have hdx₁ : 0 < u.1 - U.1 := by linarith
    have hdx₂ : 0 < V.1 - v.1 := by linarith
    nlinarith
  have hden₁ : (homMeet U u v V).2.2 ≠ 0 := ne_of_lt hdenUV
  have he := eval_polyMeetCmpX ![U, u, v, V, a, b, c, d] hden₁ hden
  have hp : 0 < ((homMeet U u v V).2.2 * (homMeet a b c d).2.2) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hden₁ hden)
  have he' : evalPoly polyMeetCmpX ![U, u, v, V, a, b, c, d] =
      (((homMeet U u v V).1 / (homMeet U u v V).2.2) -
        ((homMeet a b c d).1 / (homMeet a b c d).2.2)) *
        ((homMeet U u v V).2.2 * (homMeet a b c d).2.2) ^ 2 := by
    simpa [Fin.isValue] using he
  let x₀ := (homMeet U u v V).1 / (homMeet U u v V).2.2
  let x := (homMeet a b c d).1 / (homMeet a b c d).2.2
  let m := homMeet U u v V
  have hincU : (homLine U u).1 * m.1 + (homLine U u).2.1 * m.2.1 +
      (homLine U u).2.2 * m.2.2 = 0 := by
    dsimp [m, homMeet, homCross]
    ring
  have hincV : (homLine v V).1 * m.1 + (homLine v V).2.1 * m.2.1 +
      (homLine v V).2.2 * m.2.2 = 0 := by
    dsimp [m, homMeet, homCross]
    ring
  have hmeetU : edgeHeight U u x₀ = edgeHeight v V x₀ := by
    dsimp [x₀]
    unfold edgeHeight edgeSlope
    field_simp [hden₁, (ne_of_gt (show 0 < u.1 - U.1 by linarith))]
    unfold homLine at hincU hincV
    nlinarith [hincU]
  have hdiff : edgeHeight v V x - edgeHeight U u x =
      (edgeSlope v V - edgeSlope U u) * (x - x₀) := by
    unfold edgeHeight at hmeetU
    dsimp [x₀] at hmeetU
    unfold edgeHeight
    nlinarith [hmeetU]
  have hle : edgeHeight v V x ≤ edgeHeight U u x ↔
      edgeHeight v V x - edgeHeight U u x ≤ 0 := by constructor <;> intro h <;> linarith
  rw [hle, hdiff]
  have hneg : edgeSlope v V - edgeSlope U u < 0 := by linarith
  have hiff : (edgeSlope v V - edgeSlope U u) * (x - x₀) ≤ 0 ↔ x₀ - x ≤ 0 := by
    constructor <;> intro h <;> nlinarith
  rw [hiff]
  have hsquare : 0 < ((homMeet U u v V).2.2 * (homMeet a b c d).2.2) ^ 2 := hp
  rw [he']
  dsimp [x, x₀]
  exact (mul_nonpos_iff_pos_right hsquare).symm

theorem directionSym_agrees (U_pool : Finset Point) (U V : SymNeighbors) (z : SymSep)
    (hU : ∀ p ∈ U.points, p ∈ activePool U_pool)
    (hV : ∀ p ∈ V.points, p ∈ activePool U_pool)
    (hz : ∀ p ∈ z.points, p ∈ activePool U_pool) :
    ∀ᶠ t in PerturbCmp.levels,
      (U.point.eval t).1 < (V.point.eval t).1 →
      (∀ l, U.prev = some l → (l.eval t).1 < (U.point.eval t).1) →
      (∀ u, U.next = some u → (U.point.eval t).1 < (u.eval t).1) →
      (∀ v, V.prev = some v → (v.eval t).1 < (V.point.eval t).1) →
      (∀ r, V.next = some r → (V.point.eval t).1 < (r.eval t).1) →
      z.denomNeZero t →
      directionSym U V z = DCH.Merger.direction (U.eval t) (V.eval t) (z.evalX t) := by
  filter_upwards [suite_agrees U_pool] with t hs
  rcases hs with ⟨_, _, _, horient, h5, _, h8⟩
  intro hUV hUp hUn hVp hVn hzden
  let Up := U.point.eval t
  let Vp := V.point.eval t
  let s := edgeSlope Up Vp
  have hprev : (∃ l, U.prev = some l ∧ orientResult l U.point V.point) =
      ((U.eval t).aboveLeft s) := by
    cases hp : U.prev with
    | none => simp [SymNeighbors.eval, Neighbors.aboveLeft, hp]
    | some l =>
      have hl : l ∈ activePool U_pool := hU l (by simp [SymNeighbors.points, hp])
      have h1x : (l.eval t).1 < Up.1 := hUp l hp
      have h2x : Up.1 < Vp.1 := hUV
      have hs := horient l hl U.point (hU U.point (by simp [SymNeighbors.points]))
        V.point (hV V.point (by simp [SymNeighbors.points]))
      have hsgn := sign_gt_iff_pos (hs)
      have hcmp : orientResult l U.point V.point =
          decide (edgeSlope (l.eval t) Up < s) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        have hsgn' : 0 < orientReal (l.eval t) Up Vp ↔
            0 < orientReal (l.eval t) (U.point.eval t) (V.point.eval t) := by
          simp [Up, Vp]
        simpa [orientResult, Up, Vp, s] using
          ((hsgn.trans hsgn').trans
            (orient_aboveLeft (l.eval t) Up Vp h1x h2x).symm)
      simp [SymNeighbors.eval, Neighbors.aboveLeft, hp, hcmp, Up, Vp, s]
  have hright : (∃ r, V.next = some r ∧ orientResult U.point V.point r) =
      ((V.eval t).belowRight s) := by
    cases hp : V.next with
    | none => simp [SymNeighbors.eval, Neighbors.belowRight, hp]
    | some r =>
      have hr : r ∈ activePool U_pool := hV r (by simp [SymNeighbors.points, hp])
      have hx1 := hUV
      have hx2 := hVn r hp
      have hs := horient U.point (hU U.point (by simp [SymNeighbors.points]))
        V.point (hV V.point (by simp [SymNeighbors.points])) r hr
      have hsgn := sign_gt_iff_pos hs
      have hcmp : orientResult U.point V.point r = decide (s < edgeSlope Vp (r.eval t)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        have hsgn' : 0 < orientReal Up Vp (r.eval t) ↔
            0 < orientReal (U.point.eval t) (V.point.eval t) (r.eval t) := by simp [Up, Vp]
        simpa [orientResult, Up, Vp, s] using
          ((hsgn.trans hsgn').trans
            (orient_belowRight_V Up Vp (r.eval t) hx1 hx2).symm)
      simp [SymNeighbors.eval, Neighbors.belowRight, hp, hcmp, Up, Vp, s]
  have hbelow : (∃ u, U.next = some u ∧ orientResult U.point V.point u) =
      ((U.eval t).belowRight s) := by
    cases hp : U.next with
    | none => simp [SymNeighbors.eval, Neighbors.belowRight, hp]
    | some u =>
      have hu : u ∈ activePool U_pool := hU u (by simp [SymNeighbors.points, hp])
      have hx1 := hUV
      have hx2 := hUn u hp
      have hs := horient U.point (hU U.point (by simp [SymNeighbors.points]))
        V.point (hV V.point (by simp [SymNeighbors.points])) u hu
      have hsgn := sign_gt_iff_pos hs
      have hcmp : orientResult U.point V.point u = decide (s < edgeSlope Up (u.eval t)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        have hsgn' : 0 < orientReal Up Vp (u.eval t) ↔
            0 < orientReal (U.point.eval t) (V.point.eval t) (u.eval t) := by simp [Up, Vp]
        simpa [orientResult, Up, Vp, s] using
          ((hsgn.trans hsgn').trans
            (orient_belowRight_U Up Vp (u.eval t) hx1 hx2).symm)
      simp [SymNeighbors.eval, Neighbors.belowRight, hp, hcmp, Up, Vp, s]
  have hleft : (∃ v, V.prev = some v ∧ orientResult U.point V.point v) =
      ((V.eval t).aboveLeft s) := by
    cases hp : V.prev with
    | none => simp [SymNeighbors.eval, Neighbors.aboveLeft, hp]
    | some v =>
      have hv : v ∈ activePool U_pool := hV v (by simp [SymNeighbors.points, hp])
      have hx1 := hUV
      have hleftx := hVp v hp
      have hs := horient U.point (hU U.point (by simp [SymNeighbors.points]))
        V.point (hV V.point (by simp [SymNeighbors.points])) v hv
      have hsgn := sign_gt_iff_pos hs
      have hcmp : orientResult U.point V.point v =
          decide (edgeSlope (v.eval t) Vp < s) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        have hsgn' : 0 < orientReal Up Vp (v.eval t) ↔
            0 < orientReal (U.point.eval t) (V.point.eval t) (v.eval t) := by simp [Up, Vp]
        simpa [orientResult, Up, Vp, s] using
          ((hsgn.trans hsgn').trans
            (orient_aboveLeft_V Up Vp (v.eval t) hx1 hleftx).symm)
      simp [SymNeighbors.eval, Neighbors.aboveLeft, hp, hcmp, Up, Vp, s]
  have hshadow (u v : TaggedPoint) (hu : U.next = some u) (hv : V.prev = some v)
      (hsu : s < edgeSlope Up (u.eval t)) (hsv : edgeSlope (v.eval t) Vp < s) :
      shadowResult v V.point U.point u z =
        decide (edgeHeight (v.eval t) Vp (z.evalX t) ≤ edgeHeight Up (u.eval t) (z.evalX t)) := by
    cases z with
    | point zp _ =>
      have hzp : zp ∈ activePool U_pool := hz zp (by simp [SymSep.points])
      have hpoly := (h5 ![v, V.point, U.point, u, zp]
        (by intro i; fin_cases i <;> simp_all [SymNeighbors.points])).2.2
      have hsign := sign_ne_gt_iff_nonpos hpoly
      have hpolyEval : evalPoly polyRayShadow
          ![v.eval t, V.point.eval t, U.point.eval t, u.eval t, zp.eval t] =
          evalPoly polyRayShadow (fun i => (![v, V.point, U.point, u, zp] i).eval t) := by
        congr 1
        funext i
        fin_cases i <;> rfl
      have hxv : (v.eval t).1 < Vp.1 := hVp v hv
      have hxu : Up.1 < (u.eval t).1 := hUn u hu
      have hiff := shadow_ray_iff (v.eval t) Vp Up (u.eval t) (zp.eval t) hxv hxu
      have hsign' : (decidePred polyRayShadow ![v, V.point, U.point, u, zp] != .gt) = true ↔
          edgeHeight (v.eval t) Vp (zp.eval t).1 ≤ edgeHeight Up (u.eval t) (zp.eval t).1 := by
        have heval : evalPoly polyRayShadow
            (fun i => (![v, V.point, U.point, u, zp] i).eval t) =
            evalPoly polyRayShadow ![v.eval t, V.point.eval t, U.point.eval t, u.eval t, zp.eval t] := by
          simpa [Fin.isValue] using hpolyEval.symm
        have hsignEval : (decidePred polyRayShadow ![v, V.point, U.point, u, zp] != .gt) = true ↔
            evalPoly polyRayShadow ![v.eval t, V.point.eval t, U.point.eval t, u.eval t, zp.eval t] ≤ 0 := by
          simpa [heval] using hsign
        exact hsignEval.trans hiff.symm
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      simpa [shadowResult, Up, Vp, SymSep.evalX] using hsign'
    | meet a b c d _ _ _ _ =>
      have ha : a ∈ activePool U_pool := hz a (by simp [SymSep.points])
      have hb : b ∈ activePool U_pool := hz b (by simp [SymSep.points])
      have hc : c ∈ activePool U_pool := hz c (by simp [SymSep.points])
      have hd : d ∈ activePool U_pool := hz d (by simp [SymSep.points])
      have hpoly := (h8 ![U.point, u, v, V.point, a, b, c, d]
        (by intro i; fin_cases i <;> simp_all [SymNeighbors.points])).1
      have hsign := sign_ne_gt_iff_nonpos hpoly
      have hpolyEval : evalPoly polyMeetCmpX
          ![U.point.eval t, u.eval t, v.eval t, V.point.eval t,
            a.eval t, b.eval t, c.eval t, d.eval t] =
          evalPoly polyMeetCmpX (fun i => (![U.point, u, v, V.point, a, b, c, d] i).eval t) := by
        congr 1
        funext i
        fin_cases i <;> rfl
      have hxv : (v.eval t).1 < Vp.1 := hVp v hv
      have hxu : Up.1 < (u.eval t).1 := hUn u hu
      have hinner : edgeSlope (v.eval t) Vp < edgeSlope Up (u.eval t) := hsv.trans hsu
      have hiff := shadow_meet_iff (v.eval t) Vp Up (u.eval t) (a.eval t) (b.eval t)
        (c.eval t) (d.eval t) hxv hxu hinner (by simpa [SymSep.denomNeZero] using hzden)
      have hsign' : (decidePred polyMeetCmpX ![U.point, u, v, V.point, a, b, c, d] != .gt) = true ↔
          edgeHeight (v.eval t) Vp
            ((homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).1 /
              (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2) ≤
          edgeHeight Up (u.eval t)
            ((homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).1 /
              (homMeet (a.eval t) (b.eval t) (c.eval t) (d.eval t)).2.2) := by
        have heval : evalPoly polyMeetCmpX
            (fun i => (![U.point, u, v, V.point, a, b, c, d] i).eval t) =
            evalPoly polyMeetCmpX
              ![U.point.eval t, u.eval t, v.eval t, V.point.eval t,
                a.eval t, b.eval t, c.eval t, d.eval t] := by
          simpa [Fin.isValue] using hpolyEval.symm
        have hsignEval : (decidePred polyMeetCmpX ![U.point, u, v, V.point, a, b, c, d] != .gt) = true ↔
            evalPoly polyMeetCmpX
              ![U.point.eval t, u.eval t, v.eval t, V.point.eval t,
                a.eval t, b.eval t, c.eval t, d.eval t] ≤ 0 := by
          simpa [heval] using hsign
        exact hsignEval.trans hiff.symm
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      simpa [shadowResult, Up, Vp, SymSep.evalX] using hsign'
  by_cases h1 : (U.eval t).aboveLeft s = true
  · simp_all [directionSym, DCH.Merger.direction, SymNeighbors.eval, s, Up, Vp]
  · by_cases h2 : (V.eval t).belowRight s = true
    · simp_all [directionSym, DCH.Merger.direction, SymNeighbors.eval, s, Up, Vp]
    · by_cases h3 : (U.eval t).belowRight s = true
      · by_cases h4 : (V.eval t).aboveLeft s = true
        · have hexU : ∃ u, U.next = some u ∧ orientResult U.point V.point u = true :=
            Eq.mp hbelow.symm h3
          have hexV : ∃ v, V.prev = some v ∧ orientResult U.point V.point v = true :=
            Eq.mp hleft.symm h4
          obtain ⟨u, hu, _⟩ := hexU
          obtain ⟨v, hv, _⟩ := hexV
          have hsu : s < edgeSlope Up (u.eval t) := by
            have hdec : decide (s < edgeSlope Up (u.eval t)) = true := by
              simpa [SymNeighbors.eval, Neighbors.belowRight, hu, s, Up, Vp] using h3
            exact of_decide_eq_true hdec
          have hsv : edgeSlope (v.eval t) Vp < s := by
            have hdec : decide (edgeSlope (v.eval t) Vp < s) = true := by
              simpa [SymNeighbors.eval, Neighbors.aboveLeft, hv, s, Up, Vp] using h4
            exact of_decide_eq_true hdec
          have hmatch : (match U.next, V.prev with
              | some u', some v' => if shadowResult v' V.point U.point u' z then
                  BridgeMove.leftNext else BridgeMove.rightPrev
              | _, _ => BridgeMove.found) =
              (match (U.eval t).next, (V.eval t).prev with
              | some u', some v' => if edgeHeight v' (V.eval t).point (z.evalX t) ≤
                  edgeHeight (U.eval t).point u' (z.evalX t) then
                  BridgeMove.leftNext else BridgeMove.rightPrev
              | _, _ => BridgeMove.found) := by
            simp only [SymNeighbors.eval]
            rw [hu, hv]
            have hcond : shadowResult v V.point U.point u z = true ↔
                edgeHeight (v.eval t) Vp (z.evalX t) ≤ edgeHeight Up (u.eval t) (z.evalX t) := by
              rw [hshadow u v hu hv hsu hsv]
              simp
            simp [hcond, Up, Vp]
            rfl
          simp_all [directionSym, DCH.Merger.direction, SymNeighbors.eval, s, Up, Vp]
        · simp_all [directionSym, DCH.Merger.direction, SymNeighbors.eval, s, Up, Vp]
      · by_cases h4 : (V.eval t).aboveLeft s = true
        · simp_all [directionSym, DCH.Merger.direction, SymNeighbors.eval, s, Up, Vp]
        · simp_all [directionSym, DCH.Merger.direction, SymNeighbors.eval, s, Up, Vp]



def SearchNeighborsRow (heap : Finmap (fun _ : ℕ => Fin 10 → Word)) (addr : ℕ)
    (n : SymNeighbors) : Prop :=
  ∃ (prevAddr nextAddr : ℕ) (row : Fin 10 → Word),
    heap.lookup addr = some row ∧
    row 0 = .scalar n.point.pt.1 ∧
    row 1 = .scalar n.point.pt.2 ∧
    row 2 = .scalar (n.point.tag.code : ℝ) ∧
    row 3 = (match n.prev with | none => .nil | some _ => .ptr prevAddr) ∧
    row 4 = (match n.next with | none => .nil | some _ => .ptr nextAddr) ∧
    (match n.prev with | none => True | some q => TaggedPointRow heap prevAddr q) ∧
    (match n.next with | none => True | some q => TaggedPointRow heap nextAddr q)

abbrev DirRegs := 20 + predRegs polyOrient + predRegs polyRayShadow + predRegs polyMeetCmpX

def dirReg (n : ℕ) (h : n < DirRegs) : Fin DirRegs := ⟨n, h⟩
def dirU : Fin DirRegs := dirReg 0 (by dsimp [DirRegs]; omega)
def dirV : Fin DirRegs := dirReg 1 (by dsimp [DirRegs]; omega)
def dirZ : Fin DirRegs := dirReg 2 (by dsimp [DirRegs]; omega)
def dirOut : Fin DirRegs := dirReg 3 (by dsimp [DirRegs]; omega)
def dirNil : Fin DirRegs := dirReg 4 (by dsimp [DirRegs]; omega)
def dirZero : Fin DirRegs := dirReg 5 (by dsimp [DirRegs]; omega)
def dirOne : Fin DirRegs := dirReg 6 (by dsimp [DirRegs]; omega)
def dirPredOut : Fin DirRegs := dirReg 7 (by dsimp [DirRegs]; omega)
def dirFlagU : Fin DirRegs := dirReg 8 (by dsimp [DirRegs]; omega)
def dirFlagV : Fin DirRegs := dirReg 9 (by dsimp [DirRegs]; omega)
def dirKindZ : Fin DirRegs := dirReg 10 (by dsimp [DirRegs]; omega)
def dirPtr0 : Fin DirRegs := dirReg 11 (by dsimp [DirRegs]; omega)
def dirPtr1 : Fin DirRegs := dirReg 12 (by dsimp [DirRegs]; omega)
def dirPtr2 : Fin DirRegs := dirReg 13 (by dsimp [DirRegs]; omega)
def dirPtr3 : Fin DirRegs := dirReg 14 (by dsimp [DirRegs]; omega)
def dirPtr4 : Fin DirRegs := dirReg 15 (by dsimp [DirRegs]; omega)
def dirPtr5 : Fin DirRegs := dirReg 16 (by dsimp [DirRegs]; omega)
def dirPtr6 : Fin DirRegs := dirReg 17 (by dsimp [DirRegs]; omega)
def dirPtr7 : Fin DirRegs := dirReg 18 (by dsimp [DirRegs]; omega)
def dirTmp : Fin DirRegs := dirReg 19 (by dsimp [DirRegs]; omega)

def dirOrientMap : Fin (predRegs polyOrient) ↪ Fin DirRegs :=
  (Fin.natAddEmb 20).trans (Fin.castLEEmb (by dsimp [DirRegs]; omega))
def dirShadowMap : Fin (predRegs polyRayShadow) ↪ Fin DirRegs :=
  (Fin.natAddEmb (20 + predRegs polyOrient)).trans
    (Fin.castLEEmb (by dsimp [DirRegs]; omega))
def dirMeetMap : Fin (predRegs polyMeetCmpX) ↪ Fin DirRegs :=
  (Fin.natAddEmb (20 + predRegs polyOrient + predRegs polyRayShadow)).trans
    (Fin.castLEEmb (by dsimp [DirRegs]; omega))

def dirRead (src : Fin DirRegs) (f : Fin 10) (dst : Fin DirRegs) : Routine DirRegs 10 :=
  { labels := 2, first := 0, code := ![Instruction.read src f dst 1, Instruction.halt] }

def dirLoadPt {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin DirRegs) (i : Fin k) (src : Fin DirRegs) : Routine DirRegs 10 :=
  Routine.seq dirTmp (dirRead src 0 (ι (argXReg i)))
    (Routine.seq dirTmp (dirRead src 1 (ι (argYReg i)))
      (dirRead src 2 (ι (argTagReg i))))

def dirPredCall {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin DirRegs) : Routine DirRegs 10 :=
  Routine.seq dirPredOut (RegisterMap.program (predRoutine P) ι)
    ((Assignment.copy (ι outReg) dirPredOut).routine 10)


theorem dirRead_runs (src dst : Fin DirRegs) (f : Fin 10)
    (s : Store DirRegs 10) (addr : ℕ) (row : Fin 10 → Word)
    (hs : s.reg src = .ptr addr) (hh : s.heap.lookup addr = some row) :
    ∃ t, (dirRead src f dst).Runs s t 1 s.size ∧
      t = ⟨Function.update s.reg dst (row f), s.heap⟩ := by
  let t : Store DirRegs 10 := ⟨Function.update s.reg dst (row f), s.heap⟩
  refine ⟨t, ?_, rfl⟩
  · refine ⟨⟨1, by simp [dirRead]⟩, rfl, ?_⟩
    have hstep : (dirRead src f dst).machine.step
        ((dirRead src f dst).state (dirRead src f dst).first s) =
        some ((dirRead src f dst).state ⟨1, by simp [dirRead]⟩ t) := by
      simp [dirRead, Routine.machine, Routine.state, DCH.PointerMachine.step, hs, hh, t]
    have htrace := FingerTree.Code.Flow.Trace.step hstep
      (FingerTree.Code.Flow.Trace.refl ((dirRead src f dst).state ⟨1, by simp [dirRead]⟩ t))
    have hmax : max ((dirRead src f dst).state (dirRead src f dst).first s).heap.keys.card
        ((dirRead src f dst).state ⟨1, by simp [dirRead]⟩ t).heap.keys.card = s.heap.keys.card := by
      simp [Routine.state, t, max_self]
    rw [hmax] at htrace
    exact htrace

theorem dirLoadPt_runs {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin DirRegs) (bankHigh : ∀ r, 20 ≤ (ι r).val)
    (i : Fin k) (src : Fin DirRegs) (hsrc : src.val < 20)
    (p : TaggedPoint) (s : Store DirRegs 10) (addr : ℕ)
    (hptr : s.reg src = .ptr addr) (hrow : TaggedPointRow s.heap addr p) :
    ∃ t, (dirLoadPt ι i src).Runs s t 5 s.size ∧ t.heap = s.heap ∧
      t.reg (ι (argXReg i)) = .scalar p.pt.1 ∧
      t.reg (ι (argYReg i)) = .scalar p.pt.2 ∧
      t.reg (ι (argTagReg i)) = .scalar (p.tag.code : ℝ) := by
  obtain ⟨row, hh, h0, h1, h2⟩ := hrow
  obtain ⟨s1, hr1, hs1⟩ := dirRead_runs src (ι (argXReg i)) 0 s addr row hptr hh
  have hsrc1 : s1.reg src = .ptr addr := by
    rw [hs1]
    change Function.update s.reg (ι (argXReg i)) (row 0) src = _
    have hne : src ≠ ι (argXReg i) := by
      intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argXReg i)
      omega
    rw [Function.update_of_ne hne]
    exact hptr
  obtain ⟨s2, hr2, hs2⟩ := dirRead_runs src (ι (argYReg i)) 1 s1 addr row hsrc1 (by simpa [hs1])
  have hsrc2 : s2.reg src = .ptr addr := by
    rw [hs2]
    change Function.update s1.reg (ι (argYReg i)) (row 1) src = _
    have hne : src ≠ ι (argYReg i) := by
      intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argYReg i)
      omega
    rw [Function.update_of_ne hne]
    exact hsrc1
  obtain ⟨s3, hr3, hs3⟩ := dirRead_runs src (ι (argTagReg i)) 2 s2 addr row hsrc2 (by simpa [hs2, hs1])
  have h23 := Routine.seq_runs dirTmp hr2 hr3
  have h123 := Routine.seq_runs dirTmp hr1 h23
  have hxy : argXReg (P := P) i ≠ argYReg (P := P) i := by simp [argXReg, argYReg]
  have hxt : argXReg (P := P) i ≠ argTagReg (P := P) i := by simp [argXReg, argTagReg]
  have hyt : argYReg (P := P) i ≠ argTagReg (P := P) i := by simp [argYReg, argTagReg]
  have hs1size : s1.size = s.size := by rw [hs1]; rfl
  have hs2size : s2.size = s.size := by rw [hs2, hs1]; rfl
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1size, hs2size] at h123
    simpa [dirLoadPt, Nat.add_assoc, max_self] using h123
  · rw [hs3, hs2, hs1]
  · rw [hs3, hs2, hs1]
    simp [Function.update, hxy, hxt, h0]
  · rw [hs3, hs2]
    simp [Function.update, hyt, h1]
  · rw [hs3]
    simp [Function.update, h2]

theorem dirPredCall_runs {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin DirRegs) (_bankHigh : ∀ r, 20 ≤ (ι r).val)
    (args : Fin k → TaggedPoint) (s : Store DirRegs 10)
    (hargs : ArgsLoaded (by dsimp [predRegs]; omega) args (RegisterMap.gather ι s)) :
    ∃ t, (dirPredCall ι).Runs s t (predClock P + 2) s.size ∧
      t.heap = s.heap ∧ t.reg dirPredOut = .scalar (encode (decidePred P args)) := by
  let base := RegisterMap.gather ι s
  obtain ⟨v0, hr0, hh0, _, hout0⟩ := predRoutine_runs P args base hargs
  have hrunEmbed := RegisterMap.runs (predRoutine P) ι s.reg hr0
  rw [RegisterMap.store_gather] at hrunEmbed
  let v := RegisterMap.store ι s.reg v0
  have hheapV : v.heap = s.heap := by
    change v0.heap = s.heap
    rw [hh0]
    rfl
  have houtV : v.reg (ι outReg) = .scalar (encode (decidePred P args)) := by
    simp [v, RegisterMap.store, hout0]
  let w := v.put dirPredOut (v.reg (ι outReg))
  have hcopy : (Assignment.copy (ι outReg) dirPredOut).routine 10 |>.Runs v w 1 v.size := by
    apply Assignment.runs
    simp [Assignment.eval, w, Store.put, houtV]
  have hwhole := Routine.seq_runs dirPredOut hrunEmbed hcopy
  have hsize : v.size = s.size := congrArg (fun h => h.keys.card) hheapV
  have hbaseSize : base.size = s.size := rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · simpa [dirPredCall, hsize, hbaseSize, Nat.add_assoc] using hwhole.mono le_rfl (by omega)
  · simp [w, Store.put, hheapV]
  · simp [w, Store.put, houtV]

theorem dirLoadPt_runs_pres {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin DirRegs) (bankHigh : ∀ r, 20 ≤ (ι r).val)
    (i : Fin k) (src : Fin DirRegs) (hsrc : src.val < 20)
    (p : TaggedPoint) (s : Store DirRegs 10) (addr : ℕ)
    (hptr : s.reg src = .ptr addr) (hrow : TaggedPointRow s.heap addr p) :
    ∃ t, (dirLoadPt ι i src).Runs s t 5 s.size ∧ t.heap = s.heap ∧
      t.reg (ι (argXReg i)) = .scalar p.pt.1 ∧
      t.reg (ι (argYReg i)) = .scalar p.pt.2 ∧
      t.reg (ι (argTagReg i)) = .scalar (p.tag.code : ℝ) ∧
      (∀ r : Fin DirRegs, r.val < 20 → t.reg r = s.reg r) := by
  obtain ⟨t, hr, hh, hx, hy, ht⟩ := dirLoadPt_runs ι bankHigh i src hsrc p s addr hptr hrow
  obtain ⟨row, hhrow, h0, h1, h2⟩ := hrow
  obtain ⟨s1, hr1, hs1⟩ := dirRead_runs src (ι (argXReg i)) 0 s addr row hptr hhrow
  have hsrc1 : s1.reg src = .ptr addr := by
    rw [hs1]
    change Function.update s.reg (ι (argXReg i)) (row 0) src = _
    rw [Function.update_of_ne]
    · exact hptr
    · intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argXReg i)
      omega
  obtain ⟨s2, hr2, hs2⟩ := dirRead_runs src (ι (argYReg i)) 1 s1 addr row hsrc1 (by simpa [hs1])
  have hsrc2 : s2.reg src = .ptr addr := by
    rw [hs2]
    change Function.update s1.reg (ι (argYReg i)) (row 1) src = _
    rw [Function.update_of_ne]
    · exact hsrc1
    · intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argYReg i)
      omega
  obtain ⟨s3, hr3, hs3⟩ := dirRead_runs src (ι (argTagReg i)) 2 s2 addr row hsrc2 (by simpa [hs2, hs1])
  have h23 := Routine.seq_runs dirTmp hr2 hr3
  have h123 := Routine.seq_runs dirTmp hr1 h23
  have hs1size : s1.size = s.size := by rw [hs1]; rfl
  have hs2size : s2.size = s.size := by rw [hs2, hs1]; rfl
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1size, hs2size] at h123
    simpa [dirLoadPt, Nat.add_assoc, max_self] using h123
  · rw [hs3, hs2, hs1]
  · rw [hs3, hs2, hs1]
    have hxy : argXReg (P := P) i ≠ argYReg (P := P) i := by simp [argXReg, argYReg]
    have hxt : argXReg (P := P) i ≠ argTagReg (P := P) i := by simp [argXReg, argTagReg]
    simp [Function.update, hxy, hxt, h0]
  · rw [hs3, hs2]
    have hyt : argYReg (P := P) i ≠ argTagReg (P := P) i := by simp [argYReg, argTagReg]
    simp [Function.update, hyt, h1]
  · rw [hs3]
    simp [Function.update, h2]
  · intro r hr20
    rw [hs3, hs2, hs1]
    simp only [Function.update_apply]
    by_cases hxr : r = ι (argXReg i)
    · exfalso
      have hv := congrArg Fin.val hxr
      have hb := bankHigh (argXReg i)
      omega
    by_cases hyr : r = ι (argYReg i)
    · exfalso
      have hv := congrArg Fin.val hyr
      have hb := bankHigh (argYReg i)
      omega
    by_cases htr : r = ι (argTagReg i)
    · exfalso
      have hv := congrArg Fin.val htr
      have hb := bankHigh (argTagReg i)
      omega
    simp [hxr, hyr, htr]

theorem dirPredCall_runs_pres {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin DirRegs) (bankHigh : ∀ r, 20 ≤ (ι r).val)
    (args : Fin k → TaggedPoint) (s : Store DirRegs 10)
    (hargs : ArgsLoaded (by dsimp [predRegs]; omega) args (RegisterMap.gather ι s)) :
    ∃ t, (dirPredCall ι).Runs s t (predClock P + 2) s.size ∧ t.heap = s.heap ∧
      t.reg dirPredOut = .scalar (encode (decidePred P args)) ∧
      (∀ r : Fin DirRegs, r.val < 20 → r ≠ dirPredOut → t.reg r = s.reg r) := by
  let base := RegisterMap.gather ι s
  obtain ⟨v0, hr0, hh0, _, hout0⟩ := predRoutine_runs P args base hargs
  have hrunEmbed := RegisterMap.runs (predRoutine P) ι s.reg hr0
  rw [RegisterMap.store_gather] at hrunEmbed
  let v := RegisterMap.store ι s.reg v0
  have hheapV : v.heap = s.heap := by
    change v0.heap = s.heap
    rw [hh0]
    rfl
  have houtV : v.reg (ι outReg) = .scalar (encode (decidePred P args)) := by
    simp [v, RegisterMap.store, hout0]
  let w := v.put dirPredOut (v.reg (ι (outReg : Fin (predRegs P))))
  have hcopy : (Assignment.copy (ι outReg) dirPredOut).routine 10 |>.Runs v w 1 v.size := by
    apply Assignment.runs
    simp [Assignment.eval, w, houtV]
  have hwhole := Routine.seq_runs dirPredOut hrunEmbed hcopy
  have hsize : v.size = s.size := congrArg (fun h => h.keys.card) hheapV
  have hbaseSize : base.size = s.size := rfl
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · simpa [dirPredCall, hsize, hbaseSize, Nat.add_assoc] using hwhole.mono le_rfl (by omega)
  · simp [w, Store.put, hheapV]
  · simp [w, Store.put, houtV]
  · intro r hr20 hrne
    have hlow : r ≠ ι (outReg : Fin (predRegs P)) := by
      intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh outReg
      omega
    have hregv : v.reg r = s.reg r := by
      simp [v, RegisterMap.store, RegisterMap.words]
      intro x hx
      have hb := bankHigh x
      have hv := congrArg Fin.val hx
      omega
    simp [w, Store.put, hregv, hrne]

def dirInit : Routine DirRegs 10 :=
  Routine.seq dirNil ((Assignment.clear dirNil).routine 10)
    (Routine.seq dirZero ((Assignment.constant 0 dirZero).routine 10)
      (Routine.seq dirOne ((Assignment.constant 1 dirOne).routine 10)
        (Routine.seq dirOut ((Assignment.constant 0 dirOut).routine 10)
          (Routine.seq dirFlagU ((Assignment.constant 0 dirFlagU).routine 10)
            ((Assignment.constant 0 dirFlagV).routine 10)))))

theorem dirInit_runs (s : Store DirRegs 10) :
    ∃ t, dirInit.Runs s t 11 s.size ∧ t.heap = s.heap := by
  let s1 := s.put dirNil .nil
  let s2 := s1.put dirZero (.scalar 0)
  let s3 := s2.put dirOne (.scalar 1)
  let s4 := s3.put dirOut (.scalar 0)
  let s5 := s4.put dirFlagU (.scalar 0)
  let s6 := s5.put dirFlagV (.scalar 0)
  have h1 : ((Assignment.clear dirNil).routine 10).Runs s s1 1 s.size := by
    apply Assignment.runs
    simp [Assignment.eval, s1]
  have h2 : ((Assignment.constant 0 dirZero).routine 10).Runs s1 s2 1 s1.size := by
    apply Assignment.runs
    simp [Assignment.eval, s2]
  have h3 : ((Assignment.constant 1 dirOne).routine 10).Runs s2 s3 1 s2.size := by
    apply Assignment.runs
    simp [Assignment.eval, s3]
  have h4 : ((Assignment.constant 0 dirOut).routine 10).Runs s3 s4 1 s3.size := by
    apply Assignment.runs
    simp [Assignment.eval, s4]
  have h5 : ((Assignment.constant 0 dirFlagU).routine 10).Runs s4 s5 1 s4.size := by
    apply Assignment.runs
    simp [Assignment.eval, s5]
  have h6 : ((Assignment.constant 0 dirFlagV).routine 10).Runs s5 s6 1 s5.size := by
    apply Assignment.runs
    simp [Assignment.eval, s6]
  have h56 := Routine.seq_runs dirFlagU h5 h6
  have h456 := Routine.seq_runs dirOut h4 h56
  have h3456 := Routine.seq_runs dirOne h3 h456
  have h23456 := Routine.seq_runs dirZero h2 h3456
  have h123456 := Routine.seq_runs dirNil h1 h23456
  have hs1size : s1.size = s.size := by rfl
  have hs2size : s2.size = s.size := by rfl
  have hs3size : s3.size = s.size := by rfl
  have hs4size : s4.size = s.size := by rfl
  have hs5size : s5.size = s.size := by rfl
  rw [hs1size, hs2size, hs3size, hs4size, hs5size] at h123456
  refine ⟨s6, ?_, ?_⟩
  · simpa [dirInit, s1, s2, s3, s4, s5, s6, Store.put, Nat.add_assoc, max_self] using h123456
  · rfl

def dirIfEq (x y : Fin DirRegs) (P Q : Routine DirRegs 10) : Routine DirRegs 10 :=
  Routine.branch (.equal x y) P Q

theorem dirIfEq_true {x y : Fin DirRegs} {P Q : Routine DirRegs 10}
    {s t : Store DirRegs 10} {k p : ℕ}
    (heq : s.reg x = s.reg y) (run : P.Runs s t k p) :
    (dirIfEq x y P Q).Runs s t (k + 1) (max s.size p) :=
  Routine.branch_runs (c := .equal x y) (b := true)
    (by simp [Comparison.target, heq]) run

theorem dirIfEq_false {x y : Fin DirRegs} {P Q : Routine DirRegs 10}
    {s t : Store DirRegs 10} {k p : ℕ}
    (hne : s.reg x ≠ s.reg y) (run : Q.Runs s t k p) :
    (dirIfEq x y P Q).Runs s t (k + 1) (max s.size p) :=
  Routine.branch_runs (c := .equal x y) (b := false)
    (by simp [Comparison.target, hne]) run

def dirOrientCall (rA rB rC : Fin DirRegs) : Routine DirRegs 10 :=
  Routine.seq dirTmp (dirLoadPt dirOrientMap 0 rA)
    (Routine.seq dirTmp (dirLoadPt dirOrientMap 1 rB)
      (Routine.seq dirTmp (dirLoadPt dirOrientMap 2 rC) (dirPredCall dirOrientMap)))

def dirShadowPtCall : Routine DirRegs 10 :=
  Routine.seq dirTmp (dirLoadPt dirShadowMap 0 dirPtr0)
    (Routine.seq dirTmp (dirLoadPt dirShadowMap 1 dirV)
      (Routine.seq dirTmp (dirLoadPt dirShadowMap 2 dirU)
        (Routine.seq dirTmp (dirLoadPt dirShadowMap 3 dirPtr1)
          (Routine.seq dirTmp (dirLoadPt dirShadowMap 4 dirPtr2)
            (dirPredCall dirShadowMap)))))

def dirShadowMeetCall : Routine DirRegs 10 :=
  Routine.seq dirTmp (dirLoadPt dirMeetMap 0 dirU)
    (Routine.seq dirTmp (dirLoadPt dirMeetMap 1 dirPtr1)
      (Routine.seq dirTmp (dirLoadPt dirMeetMap 2 dirPtr0)
        (Routine.seq dirTmp (dirLoadPt dirMeetMap 3 dirV)
          (Routine.seq dirTmp (dirLoadPt dirMeetMap 4 dirPtr2)
            (Routine.seq dirTmp (dirLoadPt dirMeetMap 5 dirPtr3)
              (Routine.seq dirTmp (dirLoadPt dirMeetMap 6 dirPtr4)
                (Routine.seq dirTmp (dirLoadPt dirMeetMap 7 dirPtr5)
                  (dirPredCall dirMeetMap))))))))

def dirSetOut (code : ℝ) : Routine DirRegs 10 :=
  (Assignment.constant code dirOut).routine 10

def dirShadowBranch : Routine DirRegs 10 :=
  Routine.seq dirTmp (dirRead dirZ 0 dirKindZ)
    (dirIfEq dirKindZ dirZero
      (Routine.seq dirTmp (dirRead dirZ 1 dirPtr2)
        (Routine.seq dirTmp dirShadowPtCall
          (dirIfEq dirPredOut dirOne (dirSetOut 3) (dirSetOut 2))))
      (Routine.seq dirTmp (dirRead dirZ 1 dirPtr2)
        (Routine.seq dirTmp (dirRead dirZ 2 dirPtr3)
          (Routine.seq dirTmp (dirRead dirZ 3 dirPtr4)
            (Routine.seq dirTmp (dirRead dirZ 4 dirPtr5)
              (Routine.seq dirTmp dirShadowMeetCall
                (dirIfEq dirPredOut dirOne (dirSetOut 3) (dirSetOut 2))))))))

def dirCheckVPrev (bothAbove : Bool) : Routine DirRegs 10 :=
  Routine.seq dirTmp (dirRead dirV 3 dirPtr0)
    (dirIfEq dirPtr0 dirNil (if bothAbove then dirSetOut 2 else dirSetOut 0)
      (Routine.seq dirTmp (dirOrientCall dirU dirV dirPtr0)
        (if bothAbove then
          dirIfEq dirPredOut dirOne dirShadowBranch (dirSetOut 2)
        else
          dirIfEq dirPredOut dirOne (dirSetOut 3) (dirSetOut 0))))

def dirCheckUNext : Routine DirRegs 10 :=
  Routine.seq dirTmp (dirRead dirU 4 dirPtr1)
    (Routine.seq dirTmp (dirRead dirV 3 dirPtr0)
      (dirIfEq dirPtr1 dirNil
        (dirCheckVPrev false)
        (Routine.seq dirTmp (dirOrientCall dirU dirV dirPtr1)
          (dirIfEq dirPredOut dirOne (dirCheckVPrev true) (dirCheckVPrev false)))))

def dirCheckVNext : Routine DirRegs 10 :=
  Routine.seq dirTmp (dirRead dirV 4 dirPtr0)
    (dirIfEq dirPtr0 dirNil dirCheckUNext
      (Routine.seq dirTmp (dirOrientCall dirU dirV dirPtr0)
        (dirIfEq dirPredOut dirOne (dirSetOut 4) dirCheckUNext)))

def directionRoutine : Routine DirRegs 10 :=
  Routine.seq dirTmp dirInit
    (Routine.seq dirTmp (dirRead dirU 3 dirPtr0)
      (dirIfEq dirPtr0 dirNil dirCheckVNext
        (Routine.seq dirTmp (dirOrientCall dirPtr0 dirU dirV)
          (dirIfEq dirPredOut dirOne (dirSetOut 1) dirCheckVNext))))


private theorem dirOrientMap_high (r : Fin (predRegs polyOrient)) :
    20 ≤ (dirOrientMap r).val := by
  simp [dirOrientMap]

private theorem dirShadowMap_high (r : Fin (predRegs polyRayShadow)) :
    20 ≤ (dirShadowMap r).val := by
  simp [dirShadowMap]
  omega

private theorem dirMeetMap_high (r : Fin (predRegs polyMeetCmpX)) :
    20 ≤ (dirMeetMap r).val := by
  simp [dirMeetMap]
  omega

private theorem dirLoadPt_runs_full {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin DirRegs) (bankHigh : ∀ r, 20 ≤ (ι r).val)
    (i : Fin k) (src : Fin DirRegs) (hsrc : src.val < 20)
    (p : TaggedPoint) (s : Store DirRegs 10) (addr : ℕ)
    (hptr : s.reg src = .ptr addr) (hrow : TaggedPointRow s.heap addr p) :
    ∃ t, (dirLoadPt ι i src).Runs s t 5 s.size ∧ t.heap = s.heap ∧
      t.reg (ι (argXReg i)) = .scalar p.pt.1 ∧
      t.reg (ι (argYReg i)) = .scalar p.pt.2 ∧
      t.reg (ι (argTagReg i)) = .scalar (p.tag.code : ℝ) ∧
      (∀ r : Fin DirRegs, r ≠ ι (argXReg i) → r ≠ ι (argYReg i) →
        r ≠ ι (argTagReg i) → t.reg r = s.reg r) := by
  obtain ⟨row, hh, h0, h1, h2⟩ := hrow
  obtain ⟨s1, hr1, hs1⟩ := dirRead_runs src (ι (argXReg i)) 0 s addr row hptr hh
  have hsrc1 : s1.reg src = .ptr addr := by
    rw [hs1]
    change Function.update s.reg (ι (argXReg i)) (row 0) src = _
    rw [Function.update_of_ne]
    · exact hptr
    · intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argXReg i)
      omega
  obtain ⟨s2, hr2, hs2⟩ := dirRead_runs src (ι (argYReg i)) 1 s1 addr row hsrc1 (by simpa [hs1])
  have hsrc2 : s2.reg src = .ptr addr := by
    rw [hs2]
    change Function.update s1.reg (ι (argYReg i)) (row 1) src = _
    rw [Function.update_of_ne]
    · exact hsrc1
    · intro heq
      have hv := congrArg Fin.val heq
      have hb := bankHigh (argYReg i)
      omega
  obtain ⟨s3, hr3, hs3⟩ := dirRead_runs src (ι (argTagReg i)) 2 s2 addr row hsrc2
    (by simpa [hs2, hs1])
  have h23 := Routine.seq_runs dirTmp hr2 hr3
  have h123 := Routine.seq_runs dirTmp hr1 h23
  have hxy : argXReg (P := P) i ≠ argYReg (P := P) i := by simp [argXReg, argYReg]
  have hxt : argXReg (P := P) i ≠ argTagReg (P := P) i := by simp [argXReg, argTagReg]
  have hyt : argYReg (P := P) i ≠ argTagReg (P := P) i := by simp [argYReg, argTagReg]
  have hs1size : s1.size = s.size := by rw [hs1]; rfl
  have hs2size : s2.size = s.size := by rw [hs2, hs1]; rfl
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1size, hs2size] at h123
    simpa [dirLoadPt, Nat.add_assoc, max_self] using h123
  · rw [hs3, hs2, hs1]
  · rw [hs3, hs2, hs1]
    simp [Function.update, hxy, hxt, h0]
  · rw [hs3, hs2]
    simp [Function.update, hyt, h1]
  · rw [hs3]
    simp [Function.update, h2]
  · intro r hxr hyr htr
    rw [hs3, hs2, hs1]
    simp only [Function.update_apply]
    simp [hxr, hyr, htr]

private theorem dirLoadPt_pres_slot {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ}
    (ι : Fin (predRegs P) ↪ Fin DirRegs) {i j : Fin k} (hij : j ≠ i)
    {s t : Store DirRegs 10}
    (hpres : ∀ r : Fin DirRegs, r ≠ ι (argXReg i) → r ≠ ι (argYReg i) →
      r ≠ ι (argTagReg i) → t.reg r = s.reg r) :
    t.reg (ι (argXReg j)) = s.reg (ι (argXReg j)) ∧
      t.reg (ι (argYReg j)) = s.reg (ι (argYReg j)) ∧
      t.reg (ι (argTagReg j)) = s.reg (ι (argTagReg j)) := by
  have hji : j.val ≠ i.val := Fin.val_ne_of_ne hij
  refine ⟨?_, ?_, ?_⟩ <;> apply hpres <;> intro h'
  all_goals
    have h1 := congrArg Fin.val (ι.injective h')
    dsimp [argXReg, argYReg, argTagReg] at h1
    omega

theorem dirOrientCall_runs (rA rB rC : Fin DirRegs)
    (hrA : rA.val < 20) (hrB : rB.val < 20) (hrC : rC.val < 20)
    (a b c : TaggedPoint) (s : Store DirRegs 10)
    (addrA addrB addrC : ℕ)
    (hptrA : s.reg rA = .ptr addrA) (hptrB : s.reg rB = .ptr addrB)
    (hptrC : s.reg rC = .ptr addrC)
    (hA : TaggedPointRow s.heap addrA a) (hB : TaggedPointRow s.heap addrB b)
    (hC : TaggedPointRow s.heap addrC c) :
    ∃ t, (dirOrientCall rA rB rC).Runs s t (predClock polyOrient + 20) s.size ∧
      t.heap = s.heap ∧
      t.reg dirPredOut = .scalar (encode (decidePred polyOrient ![a, b, c])) ∧
      (∀ r : Fin DirRegs, r.val < 20 → r ≠ dirPredOut → t.reg r = s.reg r) := by
  obtain ⟨rowA, hhA, hA0, hA1, hA2⟩ := hA
  obtain ⟨rowB, hhB, hB0, hB1, hB2⟩ := hB
  obtain ⟨rowC, hhC, hC0, hC1, hC2⟩ := hC
  obtain ⟨s1, hr1, hs1, hA_x, hA_y, hA_t, hpres1⟩ :=
    dirLoadPt_runs_full dirOrientMap dirOrientMap_high 0 rA hrA a s addrA hptrA ⟨rowA, hhA, hA0, hA1, hA2⟩
  have hptrB1 : s1.reg rB = .ptr addrB := by
    rw [hpres1]
    · exact hptrB
    · intro h
      have hv := congrArg Fin.val h
      have hb := dirOrientMap_high (argXReg 0)
      omega
    · intro h
      have hv := congrArg Fin.val h
      have hb := dirOrientMap_high (argYReg 0)
      omega
    · intro h
      have hv := congrArg Fin.val h
      have hb := dirOrientMap_high (argTagReg 0)
      omega
  obtain ⟨s2, hr2, hs2, hB_x, hB_y, hB_t, hpres2⟩ :=
    dirLoadPt_runs_full dirOrientMap dirOrientMap_high 1 rB hrB b s1 addrB hptrB1
      ⟨rowB, by simpa [hs1] using hhB, hB0, hB1, hB2⟩
  have hptrC2 : s2.reg rC = .ptr addrC := by
    rw [hpres2]
    · rw [hpres1]
      · exact hptrC
      · intro h
        have hv := congrArg Fin.val h
        have hb := dirOrientMap_high (argXReg 0)
        omega
      · intro h
        have hv := congrArg Fin.val h
        have hb := dirOrientMap_high (argYReg 0)
        omega
      · intro h
        have hv := congrArg Fin.val h
        have hb := dirOrientMap_high (argTagReg 0)
        omega
    · intro h
      have hv := congrArg Fin.val h
      have hb := dirOrientMap_high (argXReg 1)
      omega
    · intro h
      have hv := congrArg Fin.val h
      have hb := dirOrientMap_high (argYReg 1)
      omega
    · intro h
      have hv := congrArg Fin.val h
      have hb := dirOrientMap_high (argTagReg 1)
      omega
  obtain ⟨s3, hr3, hs3, hC_x, hC_y, hC_t, hpres3⟩ :=
    dirLoadPt_runs_full dirOrientMap dirOrientMap_high 2 rC hrC c s2 addrC hptrC2
      ⟨rowC, by simpa [hs2, hs1] using hhC, hC0, hC1, hC2⟩
  have hA20 := dirLoadPt_pres_slot dirOrientMap (i := (1 : Fin 3)) (j := (0 : Fin 3))
    (by decide) hpres2
  have hA32 := dirLoadPt_pres_slot dirOrientMap (i := (2 : Fin 3)) (j := (0 : Fin 3))
    (by decide) hpres3
  have hB32 := dirLoadPt_pres_slot dirOrientMap (i := (2 : Fin 3)) (j := (1 : Fin 3))
    (by decide) hpres3
  have hA0x3 : s3.reg (dirOrientMap (argXReg 0)) = .scalar a.pt.1 := by
    rw [hA32.1, hA20.1, hA_x]
  have hA0y3 : s3.reg (dirOrientMap (argYReg 0)) = .scalar a.pt.2 := by
    rw [hA32.2.1, hA20.2.1, hA_y]
  have hA0t3 : s3.reg (dirOrientMap (argTagReg 0)) = .scalar (a.tag.code : ℝ) := by
    rw [hA32.2.2, hA20.2.2, hA_t]
  have hB1x3 : s3.reg (dirOrientMap (argXReg 1)) = .scalar b.pt.1 := by
    rw [hB32.1, hB_x]
  have hB1y3 : s3.reg (dirOrientMap (argYReg 1)) = .scalar b.pt.2 := by
    rw [hB32.2.1, hB_y]
  have hB1t3 : s3.reg (dirOrientMap (argTagReg 1)) = .scalar (b.tag.code : ℝ) := by
    rw [hB32.2.2, hB_t]
  have hargs : ArgsLoaded (by dsimp [predRegs]; omega) ![a, b, c]
      (RegisterMap.gather dirOrientMap s3) := by
    intro j
    fin_cases j <;> refine ⟨?_, ?_, ?_⟩
    · exact hA0x3
    · exact hA0y3
    · exact hA0t3
    · exact hB1x3
    · exact hB1y3
    · exact hB1t3
    · exact hC_x
    · exact hC_y
    · exact hC_t
  obtain ⟨s4, hp, hs4, hout, hpres4⟩ :=
    dirPredCall_runs_pres dirOrientMap dirOrientMap_high ![a, b, c] s3 hargs
  have h34 := Routine.seq_runs dirTmp hr1
    (Routine.seq_runs dirTmp hr2 (Routine.seq_runs dirTmp hr3 hp))
  have hlow : ∀ r : Fin DirRegs, r.val < 20 → s3.reg r = s.reg r := by
    intro r hr
    have hn0x : r ≠ dirOrientMap (argXReg 0) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argXReg 0); omega
    have hn0y : r ≠ dirOrientMap (argYReg 0) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argYReg 0); omega
    have hn0t : r ≠ dirOrientMap (argTagReg 0) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argTagReg 0); omega
    have hn1x : r ≠ dirOrientMap (argXReg 1) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argXReg 1); omega
    have hn1y : r ≠ dirOrientMap (argYReg 1) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argYReg 1); omega
    have hn1t : r ≠ dirOrientMap (argTagReg 1) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argTagReg 1); omega
    have hn2x : r ≠ dirOrientMap (argXReg 2) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argXReg 2); omega
    have hn2y : r ≠ dirOrientMap (argYReg 2) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argYReg 2); omega
    have hn2t : r ≠ dirOrientMap (argTagReg 2) := by
      intro h; have hv := congrArg Fin.val h; have hb := dirOrientMap_high (argTagReg 2); omega
    calc
      s3.reg r = s2.reg r := hpres3 r hn2x hn2y hn2t
      _ = s1.reg r := hpres2 r hn1x hn1y hn1t
      _ = s.reg r := hpres1 r hn0x hn0y hn0t
  have hheap : s4.heap = s.heap := by
    calc
      s4.heap = s3.heap := hs4
      _ = s2.heap := hs3
      _ = s1.heap := hs2
      _ = s.heap := hs1
  refine ⟨s4, ?_, hheap, hout, ?_⟩
  · have hs1size : s1.size = s.size := congrArg (fun h => h.keys.card) hs1
    have hs2size : s2.size = s.size := by
      calc
        s2.size = s1.size := congrArg (fun h => h.keys.card) hs2
        _ = s.size := hs1size
    have hs3size : s3.size = s.size := by
      calc
        s3.size = s2.size := congrArg (fun h => h.keys.card) hs3
        _ = s.size := hs2size
    rw [hs1size, hs2size, hs3size] at h34
    convert h34 using 1 <;> simp [dirOrientCall]
    omega
  · intro r hr20 hrout
    calc
      s4.reg r = s3.reg r := hpres4 r hr20 hrout
      _ = s.reg r := hlow r hr20

theorem dirShadowPtCall_runs
    (s : Store DirRegs 10)
    (addr0 addrV addrU addr1 addr2 : ℕ)
    (hptr0 : s.reg dirPtr0 = .ptr addr0) (hptrV : s.reg dirV = .ptr addrV)
    (hptrU : s.reg dirU = .ptr addrU) (hptr1 : s.reg dirPtr1 = .ptr addr1)
    (hptr2 : s.reg dirPtr2 = .ptr addr2)
    (hv : TaggedPointRow s.heap addr0 v) (hq : TaggedPointRow s.heap addrV q)
    (hp : TaggedPointRow s.heap addrU p) (hu : TaggedPointRow s.heap addr1 u)
    (hzp : TaggedPointRow s.heap addr2 zp) :
    ∃ t, dirShadowPtCall.Runs s t (predClock polyRayShadow + 32) s.size ∧
      t.heap = s.heap ∧
      t.reg dirPredOut = .scalar (encode (decidePred polyRayShadow ![v, q, p, u, zp])) ∧
      (∀ r : Fin DirRegs, r.val < 20 → r ≠ dirPredOut → t.reg r = s.reg r) := by
  obtain ⟨row0, hh0, h00, h01, h02⟩ := hv
  obtain ⟨rowV, hhV, hV0, hV1, hV2⟩ := hq
  obtain ⟨rowU, hhU, hU0, hU1, hU2⟩ := hp
  obtain ⟨row1, hh1, h10, h11, h12⟩ := hu
  obtain ⟨row2, hh2, h20, h21, h22⟩ := hzp
  have low_pres {i : Fin 5} {x y : Store DirRegs 10}
      (h : ∀ r : Fin DirRegs, r ≠ dirShadowMap (argXReg i) →
        r ≠ dirShadowMap (argYReg i) → r ≠ dirShadowMap (argTagReg i) → x.reg r = y.reg r) :
      ∀ r : Fin DirRegs, r.val < 20 → x.reg r = y.reg r := by
    intro r hr
    apply h
    · intro heq
      have hvv := congrArg Fin.val heq
      have hb := dirShadowMap_high (argXReg i)
      omega
    · intro heq
      have hvv := congrArg Fin.val heq
      have hb := dirShadowMap_high (argYReg i)
      omega
    · intro heq
      have hvv := congrArg Fin.val heq
      have hb := dirShadowMap_high (argTagReg i)
      omega
  obtain ⟨s1, hr1, hs1, hvx, hvy, hvt, hpr1⟩ :=
    dirLoadPt_runs_full dirShadowMap dirShadowMap_high 0 dirPtr0
      (by change 11 < 20; omega) v s addr0 hptr0
      ⟨row0, hh0, h00, h01, h02⟩
  have hptrV1 : s1.reg dirV = .ptr addrV := by
    rw [low_pres hpr1 dirV (by change 1 < 20; omega), hptrV]
  obtain ⟨s2, hr2, hs2, hqx, hqy, hqt, hpr2⟩ :=
    dirLoadPt_runs_full dirShadowMap dirShadowMap_high 1 dirV
      (by change 1 < 20; omega) q s1 addrV hptrV1
      ⟨rowV, by simpa [hs1] using hhV, hV0, hV1, hV2⟩
  have hptrU2 : s2.reg dirU = .ptr addrU := by
    rw [low_pres hpr2 dirU (by change 0 < 20; omega)]
    rw [low_pres hpr1 dirU (by change 0 < 20; omega), hptrU]
  obtain ⟨s3, hr3, hs3, hpx, hpy, hpt, hpr3⟩ :=
    dirLoadPt_runs_full dirShadowMap dirShadowMap_high 2 dirU
      (by change 0 < 20; omega) p s2 addrU hptrU2
      ⟨rowU, by simpa [hs2, hs1] using hhU, hU0, hU1, hU2⟩
  have hptr1_3 : s3.reg dirPtr1 = .ptr addr1 := by
    rw [low_pres hpr3 dirPtr1 (by change 12 < 20; omega)]
    rw [low_pres hpr2 dirPtr1 (by change 12 < 20; omega)]
    rw [low_pres hpr1 dirPtr1 (by change 12 < 20; omega), hptr1]
  obtain ⟨s4, hr4, hs4, hux, huy, hut, hpr4⟩ :=
    dirLoadPt_runs_full dirShadowMap dirShadowMap_high 3 dirPtr1
      (by change 12 < 20; omega) u s3 addr1 hptr1_3
      ⟨row1, by simpa [hs3, hs2, hs1] using hh1, h10, h11, h12⟩
  have hptr2_4 : s4.reg dirPtr2 = .ptr addr2 := by
    rw [low_pres hpr4 dirPtr2 (by change 13 < 20; omega)]
    rw [low_pres hpr3 dirPtr2 (by change 13 < 20; omega)]
    rw [low_pres hpr2 dirPtr2 (by change 13 < 20; omega)]
    rw [low_pres hpr1 dirPtr2 (by change 13 < 20; omega), hptr2]
  obtain ⟨s5, hr5, hs5, hzpx, hzpy, hzpt, hpr5⟩ :=
    dirLoadPt_runs_full dirShadowMap dirShadowMap_high 4 dirPtr2
      (by change 13 < 20; omega) zp s4 addr2 hptr2_4
      ⟨row2, by simpa [hs4, hs3, hs2, hs1] using hh2, h20, h21, h22⟩
  have h10p := dirLoadPt_pres_slot dirShadowMap (i := (1 : Fin 5)) (j := (0 : Fin 5))
    (by decide) hpr2
  have h20p := dirLoadPt_pres_slot dirShadowMap (i := (2 : Fin 5)) (j := (0 : Fin 5))
    (by decide) hpr3
  have h21p := dirLoadPt_pres_slot dirShadowMap (i := (2 : Fin 5)) (j := (1 : Fin 5))
    (by decide) hpr3
  have h30p := dirLoadPt_pres_slot dirShadowMap (i := (3 : Fin 5)) (j := (0 : Fin 5))
    (by decide) hpr4
  have h31p := dirLoadPt_pres_slot dirShadowMap (i := (3 : Fin 5)) (j := (1 : Fin 5))
    (by decide) hpr4
  have h32p := dirLoadPt_pres_slot dirShadowMap (i := (3 : Fin 5)) (j := (2 : Fin 5))
    (by decide) hpr4
  have h40p := dirLoadPt_pres_slot dirShadowMap (i := (4 : Fin 5)) (j := (0 : Fin 5))
    (by decide) hpr5
  have h41p := dirLoadPt_pres_slot dirShadowMap (i := (4 : Fin 5)) (j := (1 : Fin 5))
    (by decide) hpr5
  have h42p := dirLoadPt_pres_slot dirShadowMap (i := (4 : Fin 5)) (j := (2 : Fin 5))
    (by decide) hpr5
  have h43p := dirLoadPt_pres_slot dirShadowMap (i := (4 : Fin 5)) (j := (3 : Fin 5))
    (by decide) hpr5
  have hargs : ArgsLoaded (by dsimp [predRegs]; omega) ![v, q, p, u, zp]
      (RegisterMap.gather dirShadowMap s5) := by
    intro j
    fin_cases j <;> refine ⟨?_, ?_, ?_⟩
    · exact h40p.1.trans (h30p.1.trans (h20p.1.trans (h10p.1.trans hvx)))
    · exact h40p.2.1.trans (h30p.2.1.trans (h20p.2.1.trans (h10p.2.1.trans hvy)))
    · exact h40p.2.2.trans (h30p.2.2.trans (h20p.2.2.trans (h10p.2.2.trans hvt)))
    · exact h41p.1.trans (h31p.1.trans (h21p.1.trans hqx))
    · exact h41p.2.1.trans (h31p.2.1.trans (h21p.2.1.trans hqy))
    · exact h41p.2.2.trans (h31p.2.2.trans (h21p.2.2.trans hqt))
    · exact h42p.1.trans (h32p.1.trans hpx)
    · exact h42p.2.1.trans (h32p.2.1.trans hpy)
    · exact h42p.2.2.trans (h32p.2.2.trans hpt)
    · exact h43p.1.trans hux
    · exact h43p.2.1.trans huy
    · exact h43p.2.2.trans hut
    · exact hzpx
    · exact hzpy
    · exact hzpt
  obtain ⟨s6, hpred, hs6, hout, hpres6⟩ :=
    dirPredCall_runs_pres dirShadowMap dirShadowMap_high ![v, q, p, u, zp] s5 hargs
  have hseq := Routine.seq_runs dirTmp hr1
    (Routine.seq_runs dirTmp hr2
      (Routine.seq_runs dirTmp hr3
        (Routine.seq_runs dirTmp hr4
          (Routine.seq_runs dirTmp hr5 hpred))))
  have hheap : s6.heap = s.heap := by
    calc
      s6.heap = s5.heap := hs6
      _ = s4.heap := hs5
      _ = s3.heap := hs4
      _ = s2.heap := hs3
      _ = s1.heap := hs2
      _ = s.heap := hs1
  have hlow : ∀ r : Fin DirRegs, r.val < 20 → s5.reg r = s.reg r := by
    intro r hr
    calc
      s5.reg r = s4.reg r := low_pres hpr5 r hr
      _ = s3.reg r := low_pres hpr4 r hr
      _ = s2.reg r := low_pres hpr3 r hr
      _ = s1.reg r := low_pres hpr2 r hr
      _ = s.reg r := low_pres hpr1 r hr
  refine ⟨s6, ?_, hheap, hout, ?_⟩
  · have hs1size : s1.size = s.size := congrArg (fun h => h.keys.card) hs1
    have hs2size : s2.size = s.size := by
      calc s2.size = s1.size := congrArg (fun h => h.keys.card) hs2
        _ = s.size := hs1size
    have hs3size : s3.size = s.size := by
      calc s3.size = s2.size := congrArg (fun h => h.keys.card) hs3
        _ = s.size := hs2size
    have hs4size : s4.size = s.size := by
      calc s4.size = s3.size := congrArg (fun h => h.keys.card) hs4
        _ = s.size := hs3size
    have hs5size : s5.size = s.size := by
      calc s5.size = s4.size := congrArg (fun h => h.keys.card) hs5
        _ = s.size := hs4size
    rw [hs1size, hs2size, hs3size, hs4size, hs5size] at hseq
    convert hseq using 1 <;> simp [dirShadowPtCall]
    omega
  · intro r hr hrout
    exact (hpres6 r hr hrout).trans (hlow r hr)

theorem dirShadowMeetCall_runs
    (s : Store DirRegs 10)
    (addrU addr1 addr0 addrV addr2 addr3 addr4 addr5 : ℕ)
    (hptrU : s.reg dirU = .ptr addrU) (hptr1 : s.reg dirPtr1 = .ptr addr1)
    (hptr0 : s.reg dirPtr0 = .ptr addr0) (hptrV : s.reg dirV = .ptr addrV)
    (hptr2 : s.reg dirPtr2 = .ptr addr2) (hptr3 : s.reg dirPtr3 = .ptr addr3)
    (hptr4 : s.reg dirPtr4 = .ptr addr4) (hptr5 : s.reg dirPtr5 = .ptr addr5)
    (hp : TaggedPointRow s.heap addrU p) (hu : TaggedPointRow s.heap addr1 u)
    (hv : TaggedPointRow s.heap addr0 v) (hq : TaggedPointRow s.heap addrV q)
    (ha : TaggedPointRow s.heap addr2 a) (hb : TaggedPointRow s.heap addr3 b)
    (hc : TaggedPointRow s.heap addr4 c) (hd : TaggedPointRow s.heap addr5 d) :
    ∃ t, dirShadowMeetCall.Runs s t (predClock polyMeetCmpX + 50) s.size ∧
      t.heap = s.heap ∧
      t.reg dirPredOut = .scalar (encode (decidePred polyMeetCmpX ![p, u, v, q, a, b, c, d])) ∧
      (∀ r : Fin DirRegs, r.val < 20 → r ≠ dirPredOut → t.reg r = s.reg r) := by
  obtain ⟨rowU, hhU, hU0, hU1, hU2⟩ := hp
  obtain ⟨row1, hh1, h10, h11, h12⟩ := hu
  obtain ⟨row0, hh0, h00, h01, h02⟩ := hv
  obtain ⟨rowV, hhV, hV0, hV1, hV2⟩ := hq
  obtain ⟨row2, hh2, h20, h21, h22⟩ := ha
  obtain ⟨row3, hh3, h30, h31, h32⟩ := hb
  obtain ⟨row4, hh4, h40, h41, h42⟩ := hc
  obtain ⟨row5, hh5, h50, h51, h52⟩ := hd
  have low_pres {i : Fin 8} {x y : Store DirRegs 10}
      (h : ∀ r : Fin DirRegs, r ≠ dirMeetMap (argXReg i) →
        r ≠ dirMeetMap (argYReg i) → r ≠ dirMeetMap (argTagReg i) → x.reg r = y.reg r) :
      ∀ r : Fin DirRegs, r.val < 20 → x.reg r = y.reg r := by
    intro r hr
    apply h
    · intro heq
      have hvv := congrArg Fin.val heq
      have hb := dirMeetMap_high (argXReg i)
      omega
    · intro heq
      have hvv := congrArg Fin.val heq
      have hb := dirMeetMap_high (argYReg i)
      omega
    · intro heq
      have hvv := congrArg Fin.val heq
      have hb := dirMeetMap_high (argTagReg i)
      omega
  obtain ⟨s1, hr1, hs1, h1x, h1y, h1t, hpr1⟩ :=
    dirLoadPt_runs_full dirMeetMap dirMeetMap_high 0 dirU
      (by change 0 < 20; omega) p s addrU hptrU
      ⟨rowU, hhU, hU0, hU1, hU2⟩
  have hptr1_2 : s1.reg dirPtr1 = .ptr addr1 := by
    rw [low_pres hpr1 dirPtr1 (by change 12 < 20; omega)]
    rw [hptr1]
  obtain ⟨s2, hr2, hs2, h2x, h2y, h2t, hpr2⟩ :=
    dirLoadPt_runs_full dirMeetMap dirMeetMap_high 1 dirPtr1
      (by change 12 < 20; omega) u s1 addr1 hptr1_2
      ⟨row1, by simpa [hs1] using hh1, h10, h11, h12⟩
  have hptr0_3 : s2.reg dirPtr0 = .ptr addr0 := by
    rw [low_pres hpr2 dirPtr0 (by change 11 < 20; omega)]
    rw [low_pres hpr1 dirPtr0 (by change 11 < 20; omega)]
    rw [hptr0]
  obtain ⟨s3, hr3, hs3, h3x, h3y, h3t, hpr3⟩ :=
    dirLoadPt_runs_full dirMeetMap dirMeetMap_high 2 dirPtr0
      (by change 11 < 20; omega) v s2 addr0 hptr0_3
      ⟨row0, by simpa [hs2, hs1] using hh0, h00, h01, h02⟩
  have hptrV_4 : s3.reg dirV = .ptr addrV := by
    rw [low_pres hpr3 dirV (by change 1 < 20; omega)]
    rw [low_pres hpr2 dirV (by change 1 < 20; omega)]
    rw [low_pres hpr1 dirV (by change 1 < 20; omega)]
    rw [hptrV]
  obtain ⟨s4, hr4, hs4, h4x, h4y, h4t, hpr4⟩ :=
    dirLoadPt_runs_full dirMeetMap dirMeetMap_high 3 dirV
      (by change 1 < 20; omega) q s3 addrV hptrV_4
      ⟨rowV, by simpa [hs3, hs2, hs1] using hhV, hV0, hV1, hV2⟩
  have hptr2_5 : s4.reg dirPtr2 = .ptr addr2 := by
    rw [low_pres hpr4 dirPtr2 (by change 13 < 20; omega)]
    rw [low_pres hpr3 dirPtr2 (by change 13 < 20; omega)]
    rw [low_pres hpr2 dirPtr2 (by change 13 < 20; omega)]
    rw [low_pres hpr1 dirPtr2 (by change 13 < 20; omega)]
    rw [hptr2]
  obtain ⟨s5, hr5, hs5, h5x, h5y, h5t, hpr5⟩ :=
    dirLoadPt_runs_full dirMeetMap dirMeetMap_high 4 dirPtr2
      (by change 13 < 20; omega) a s4 addr2 hptr2_5
      ⟨row2, by simpa [hs4, hs3, hs2, hs1] using hh2, h20, h21, h22⟩
  have hptr3_6 : s5.reg dirPtr3 = .ptr addr3 := by
    rw [low_pres hpr5 dirPtr3 (by change 14 < 20; omega)]
    rw [low_pres hpr4 dirPtr3 (by change 14 < 20; omega)]
    rw [low_pres hpr3 dirPtr3 (by change 14 < 20; omega)]
    rw [low_pres hpr2 dirPtr3 (by change 14 < 20; omega)]
    rw [low_pres hpr1 dirPtr3 (by change 14 < 20; omega)]
    rw [hptr3]
  obtain ⟨s6, hr6, hs6, h6x, h6y, h6t, hpr6⟩ :=
    dirLoadPt_runs_full dirMeetMap dirMeetMap_high 5 dirPtr3
      (by change 14 < 20; omega) b s5 addr3 hptr3_6
      ⟨row3, by simpa [hs5, hs4, hs3, hs2, hs1] using hh3, h30, h31, h32⟩
  have hptr4_7 : s6.reg dirPtr4 = .ptr addr4 := by
    rw [low_pres hpr6 dirPtr4 (by change 15 < 20; omega)]
    rw [low_pres hpr5 dirPtr4 (by change 15 < 20; omega)]
    rw [low_pres hpr4 dirPtr4 (by change 15 < 20; omega)]
    rw [low_pres hpr3 dirPtr4 (by change 15 < 20; omega)]
    rw [low_pres hpr2 dirPtr4 (by change 15 < 20; omega)]
    rw [low_pres hpr1 dirPtr4 (by change 15 < 20; omega)]
    rw [hptr4]
  obtain ⟨s7, hr7, hs7, h7x, h7y, h7t, hpr7⟩ :=
    dirLoadPt_runs_full dirMeetMap dirMeetMap_high 6 dirPtr4
      (by change 15 < 20; omega) c s6 addr4 hptr4_7
      ⟨row4, by simpa [hs6, hs5, hs4, hs3, hs2, hs1] using hh4, h40, h41, h42⟩
  have hptr5_8 : s7.reg dirPtr5 = .ptr addr5 := by
    rw [low_pres hpr7 dirPtr5 (by change 16 < 20; omega)]
    rw [low_pres hpr6 dirPtr5 (by change 16 < 20; omega)]
    rw [low_pres hpr5 dirPtr5 (by change 16 < 20; omega)]
    rw [low_pres hpr4 dirPtr5 (by change 16 < 20; omega)]
    rw [low_pres hpr3 dirPtr5 (by change 16 < 20; omega)]
    rw [low_pres hpr2 dirPtr5 (by change 16 < 20; omega)]
    rw [low_pres hpr1 dirPtr5 (by change 16 < 20; omega)]
    rw [hptr5]
  obtain ⟨s8, hr8, hs8, h8x, h8y, h8t, hpr8⟩ :=
    dirLoadPt_runs_full dirMeetMap dirMeetMap_high 7 dirPtr5
      (by change 16 < 20; omega) d s7 addr5 hptr5_8
      ⟨row5, by simpa [hs7, hs6, hs5, hs4, hs3, hs2, hs1] using hh5, h50, h51, h52⟩
  have h10p := dirLoadPt_pres_slot dirMeetMap (i := (1 : Fin 8)) (j := (0 : Fin 8))
    (by decide) hpr2
  have h20p := dirLoadPt_pres_slot dirMeetMap (i := (2 : Fin 8)) (j := (0 : Fin 8))
    (by decide) hpr3
  have h21p := dirLoadPt_pres_slot dirMeetMap (i := (2 : Fin 8)) (j := (1 : Fin 8))
    (by decide) hpr3
  have h30p := dirLoadPt_pres_slot dirMeetMap (i := (3 : Fin 8)) (j := (0 : Fin 8))
    (by decide) hpr4
  have h31p := dirLoadPt_pres_slot dirMeetMap (i := (3 : Fin 8)) (j := (1 : Fin 8))
    (by decide) hpr4
  have h32p := dirLoadPt_pres_slot dirMeetMap (i := (3 : Fin 8)) (j := (2 : Fin 8))
    (by decide) hpr4
  have h40p := dirLoadPt_pres_slot dirMeetMap (i := (4 : Fin 8)) (j := (0 : Fin 8))
    (by decide) hpr5
  have h41p := dirLoadPt_pres_slot dirMeetMap (i := (4 : Fin 8)) (j := (1 : Fin 8))
    (by decide) hpr5
  have h42p := dirLoadPt_pres_slot dirMeetMap (i := (4 : Fin 8)) (j := (2 : Fin 8))
    (by decide) hpr5
  have h43p := dirLoadPt_pres_slot dirMeetMap (i := (4 : Fin 8)) (j := (3 : Fin 8))
    (by decide) hpr5
  have h50p := dirLoadPt_pres_slot dirMeetMap (i := (5 : Fin 8)) (j := (0 : Fin 8))
    (by decide) hpr6
  have h51p := dirLoadPt_pres_slot dirMeetMap (i := (5 : Fin 8)) (j := (1 : Fin 8))
    (by decide) hpr6
  have h52p := dirLoadPt_pres_slot dirMeetMap (i := (5 : Fin 8)) (j := (2 : Fin 8))
    (by decide) hpr6
  have h53p := dirLoadPt_pres_slot dirMeetMap (i := (5 : Fin 8)) (j := (3 : Fin 8))
    (by decide) hpr6
  have h54p := dirLoadPt_pres_slot dirMeetMap (i := (5 : Fin 8)) (j := (4 : Fin 8))
    (by decide) hpr6
  have h60p := dirLoadPt_pres_slot dirMeetMap (i := (6 : Fin 8)) (j := (0 : Fin 8))
    (by decide) hpr7
  have h61p := dirLoadPt_pres_slot dirMeetMap (i := (6 : Fin 8)) (j := (1 : Fin 8))
    (by decide) hpr7
  have h62p := dirLoadPt_pres_slot dirMeetMap (i := (6 : Fin 8)) (j := (2 : Fin 8))
    (by decide) hpr7
  have h63p := dirLoadPt_pres_slot dirMeetMap (i := (6 : Fin 8)) (j := (3 : Fin 8))
    (by decide) hpr7
  have h64p := dirLoadPt_pres_slot dirMeetMap (i := (6 : Fin 8)) (j := (4 : Fin 8))
    (by decide) hpr7
  have h65p := dirLoadPt_pres_slot dirMeetMap (i := (6 : Fin 8)) (j := (5 : Fin 8))
    (by decide) hpr7
  have h70p := dirLoadPt_pres_slot dirMeetMap (i := (7 : Fin 8)) (j := (0 : Fin 8))
    (by decide) hpr8
  have h71p := dirLoadPt_pres_slot dirMeetMap (i := (7 : Fin 8)) (j := (1 : Fin 8))
    (by decide) hpr8
  have h72p := dirLoadPt_pres_slot dirMeetMap (i := (7 : Fin 8)) (j := (2 : Fin 8))
    (by decide) hpr8
  have h73p := dirLoadPt_pres_slot dirMeetMap (i := (7 : Fin 8)) (j := (3 : Fin 8))
    (by decide) hpr8
  have h74p := dirLoadPt_pres_slot dirMeetMap (i := (7 : Fin 8)) (j := (4 : Fin 8))
    (by decide) hpr8
  have h75p := dirLoadPt_pres_slot dirMeetMap (i := (7 : Fin 8)) (j := (5 : Fin 8))
    (by decide) hpr8
  have h76p := dirLoadPt_pres_slot dirMeetMap (i := (7 : Fin 8)) (j := (6 : Fin 8))
    (by decide) hpr8
  have hargs : ArgsLoaded (by dsimp [predRegs]; omega) ![p, u, v, q, a, b, c, d]
      (RegisterMap.gather dirMeetMap s8) := by
    intro j
    fin_cases j <;> refine ⟨?_, ?_, ?_⟩
    · exact h70p.1.trans (h60p.1.trans (h50p.1.trans (h40p.1.trans (h30p.1.trans (h20p.1.trans (h10p.1.trans (h1x)))))))
    · exact h70p.2.1.trans (h60p.2.1.trans (h50p.2.1.trans (h40p.2.1.trans (h30p.2.1.trans (h20p.2.1.trans (h10p.2.1.trans (h1y)))))))
    · exact h70p.2.2.trans (h60p.2.2.trans (h50p.2.2.trans (h40p.2.2.trans (h30p.2.2.trans (h20p.2.2.trans (h10p.2.2.trans (h1t)))))))
    · exact h71p.1.trans (h61p.1.trans (h51p.1.trans (h41p.1.trans (h31p.1.trans (h21p.1.trans (h2x))))))
    · exact h71p.2.1.trans (h61p.2.1.trans (h51p.2.1.trans (h41p.2.1.trans (h31p.2.1.trans (h21p.2.1.trans (h2y))))))
    · exact h71p.2.2.trans (h61p.2.2.trans (h51p.2.2.trans (h41p.2.2.trans (h31p.2.2.trans (h21p.2.2.trans (h2t))))))
    · exact h72p.1.trans (h62p.1.trans (h52p.1.trans (h42p.1.trans (h32p.1.trans (h3x)))))
    · exact h72p.2.1.trans (h62p.2.1.trans (h52p.2.1.trans (h42p.2.1.trans (h32p.2.1.trans (h3y)))))
    · exact h72p.2.2.trans (h62p.2.2.trans (h52p.2.2.trans (h42p.2.2.trans (h32p.2.2.trans (h3t)))))
    · exact h73p.1.trans (h63p.1.trans (h53p.1.trans (h43p.1.trans (h4x))))
    · exact h73p.2.1.trans (h63p.2.1.trans (h53p.2.1.trans (h43p.2.1.trans (h4y))))
    · exact h73p.2.2.trans (h63p.2.2.trans (h53p.2.2.trans (h43p.2.2.trans (h4t))))
    · exact h74p.1.trans (h64p.1.trans (h54p.1.trans (h5x)))
    · exact h74p.2.1.trans (h64p.2.1.trans (h54p.2.1.trans (h5y)))
    · exact h74p.2.2.trans (h64p.2.2.trans (h54p.2.2.trans (h5t)))
    · exact h75p.1.trans (h65p.1.trans (h6x))
    · exact h75p.2.1.trans (h65p.2.1.trans (h6y))
    · exact h75p.2.2.trans (h65p.2.2.trans (h6t))
    · exact h76p.1.trans (h7x)
    · exact h76p.2.1.trans (h7y)
    · exact h76p.2.2.trans (h7t)
    · exact h8x
    · exact h8y
    · exact h8t
  obtain ⟨s9, hpred, hs9, hout, hpres9⟩ :=
    dirPredCall_runs_pres dirMeetMap dirMeetMap_high ![p, u, v, q, a, b, c, d] s8 hargs
  have hseq := Routine.seq_runs dirTmp hr1 (Routine.seq_runs dirTmp hr2 (Routine.seq_runs dirTmp hr3 (Routine.seq_runs dirTmp hr4 (Routine.seq_runs dirTmp hr5 (Routine.seq_runs dirTmp hr6 (Routine.seq_runs dirTmp hr7 (Routine.seq_runs dirTmp hr8 (hpred))))))))
  have hheap : s9.heap = s.heap := by
    calc
      s9.heap = s8.heap := hs9
      _ = s7.heap := hs8
      _ = s6.heap := hs7
      _ = s5.heap := hs6
      _ = s4.heap := hs5
      _ = s3.heap := hs4
      _ = s2.heap := hs3
      _ = s1.heap := hs2
      _ = s.heap := hs1
  have hlow : ∀ r : Fin DirRegs, r.val < 20 → s8.reg r = s.reg r := by
    intro r hr
    calc
      s8.reg r = s7.reg r := low_pres hpr8 r hr
      s7.reg r = s6.reg r := low_pres hpr7 r hr
      s6.reg r = s5.reg r := low_pres hpr6 r hr
      s5.reg r = s4.reg r := low_pres hpr5 r hr
      s4.reg r = s3.reg r := low_pres hpr4 r hr
      s3.reg r = s2.reg r := low_pres hpr3 r hr
      s2.reg r = s1.reg r := low_pres hpr2 r hr
      s1.reg r = s.reg r := low_pres hpr1 r hr
  refine ⟨s9, ?_, hheap, hout, ?_⟩
  · have hs1size : s1.size = s.size := congrArg (fun h => h.keys.card) hs1
    have hs2size : s2.size = s.size := by
      calc
        s2.size = s1.size := congrArg (fun h => h.keys.card) hs2
        _ = s.size := hs1size
    have hs3size : s3.size = s.size := by
      calc
        s3.size = s2.size := congrArg (fun h => h.keys.card) hs3
        _ = s.size := hs2size
    have hs4size : s4.size = s.size := by
      calc
        s4.size = s3.size := congrArg (fun h => h.keys.card) hs4
        _ = s.size := hs3size
    have hs5size : s5.size = s.size := by
      calc
        s5.size = s4.size := congrArg (fun h => h.keys.card) hs5
        _ = s.size := hs4size
    have hs6size : s6.size = s.size := by
      calc
        s6.size = s5.size := congrArg (fun h => h.keys.card) hs6
        _ = s.size := hs5size
    have hs7size : s7.size = s.size := by
      calc
        s7.size = s6.size := congrArg (fun h => h.keys.card) hs7
        _ = s.size := hs6size
    have hs8size : s8.size = s.size := by
      calc
        s8.size = s7.size := congrArg (fun h => h.keys.card) hs8
        _ = s.size := hs7size
    rw [hs1size, hs2size, hs3size, hs4size, hs5size, hs6size, hs7size, hs8size] at hseq
    convert hseq using 1 <;> simp [dirShadowMeetCall]
    omega
  · intro r hr hrout
    exact (hpres9 r hr hrout).trans (hlow r hr)


private theorem encode_eq_one_iff (o : Ordering) : encode o = 1 ↔ o = .gt := by
  cases o <;> norm_num [encode]

private theorem SearchNeighborsRow.pointRow {heap addr n}
    (h : SearchNeighborsRow heap addr n) : TaggedPointRow heap addr n.point := by
  obtain ⟨_, _, row, hh, hx, hy, ht, _⟩ := h
  exact ⟨row, hh, hx, hy, ht⟩

private structure DirFrame (s t : Store DirRegs 10) : Prop where
  heap : t.heap = s.heap
  regs : ∀ r : Fin DirRegs, r.val < 7 → r ≠ dirOut → t.reg r = s.reg r

private theorem DirFrame.trans {s t u : Store DirRegs 10}
    (h : DirFrame s t) (h' : DirFrame t u) : DirFrame s u :=
  ⟨h'.heap.trans h.heap, fun r hr hn => (h'.regs r hr hn).trans (h.regs r hr hn)⟩

private theorem DirFrame.size {s t : Store DirRegs 10} (h : DirFrame s t) :
    t.size = s.size := congrArg (fun heap => heap.keys.card) h.heap

private structure DirReady (s : Store DirRegs 10) (addrU addrV addrZ : ℕ)
    (U V : SymNeighbors) (z : SymSep) : Prop where
  uptr : s.reg dirU = .ptr addrU
  vptr : s.reg dirV = .ptr addrV
  zptr : s.reg dirZ = .ptr addrZ
  nil : s.reg dirNil = .nil
  zero : s.reg dirZero = .scalar 0
  one : s.reg dirOne = .scalar 1
  urow : SearchNeighborsRow s.heap addrU U
  vrow : SearchNeighborsRow s.heap addrV V
  zrow : SymSepRow s.heap addrZ z

private theorem DirReady.transfer {s t : Store DirRegs 10} {addrU addrV addrZ U V z}
    (h : DirReady s addrU addrV addrZ U V z) (hf : DirFrame s t) :
    DirReady t addrU addrV addrZ U V z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hf.regs dirU (by decide) (by decide)).trans h.uptr
  · exact (hf.regs dirV (by decide) (by decide)).trans h.vptr
  · exact (hf.regs dirZ (by decide) (by decide)).trans h.zptr
  · exact (hf.regs dirNil (by decide) (by decide)).trans h.nil
  · exact (hf.regs dirZero (by decide) (by decide)).trans h.zero
  · exact (hf.regs dirOne (by decide) (by decide)).trans h.one
  · simpa only [hf.heap] using h.urow
  · simpa only [hf.heap] using h.vrow
  · simpa only [hf.heap] using h.zrow

private def DirCorrect (P : Routine DirRegs 10) (s : Store DirRegs 10)
    (clock : ℕ) (m : BridgeMove) : Prop :=
  ∃ t, P.Runs s t clock s.size ∧ DirFrame s t ∧ t.reg dirOut = .scalar (moveCode m)

private theorem DirCorrect.mono {P s k k' m} (h : DirCorrect P s k m)
    (hk : k ≤ k') : DirCorrect P s k' m := by
  obtain ⟨t, hr, hf, ho⟩ := h
  exact ⟨t, hr.mono hk le_rfl, hf, ho⟩

private theorem dirSeq_correct {P Q s t k l m}
    (hr : P.Runs s t k s.size) (hf : DirFrame s t) (hq : DirCorrect Q t l m) :
    DirCorrect (Routine.seq dirTmp P Q) s (k + 1 + l) m := by
  obtain ⟨u, hu, hfu, ho⟩ := hq
  refine ⟨u, ?_, hf.trans hfu, ho⟩
  simpa only [hf.size, max_self] using Routine.seq_runs dirTmp hr hu

private theorem dirIf_correct_true {x y P Q s k m}
    (he : s.reg x = s.reg y) (h : DirCorrect P s k m) :
    DirCorrect (dirIfEq x y P Q) s (k + 1) m := by
  obtain ⟨t, hr, hf, ho⟩ := h
  exact ⟨t, by simpa only [max_self] using dirIfEq_true he hr, hf, ho⟩

private theorem dirIf_correct_false {x y P Q s k m}
    (he : s.reg x ≠ s.reg y) (h : DirCorrect Q s k m) :
    DirCorrect (dirIfEq x y P Q) s (k + 1) m := by
  obtain ⟨t, hr, hf, ho⟩ := h
  exact ⟨t, by simpa only [max_self] using dirIfEq_false he hr, hf, ho⟩

private theorem dirSetOut_runs (code : ℝ) (s : Store DirRegs 10) :
    ∃ t, (dirSetOut code).Runs s t 1 s.size ∧ t.heap = s.heap ∧
      t.reg dirOut = .scalar code ∧ (∀ r, r ≠ dirOut → t.reg r = s.reg r) := by
  refine ⟨s.put dirOut (.scalar code), ?_, rfl, ?_, ?_⟩
  · apply Assignment.runs
    simp [Assignment.eval]
  · simp [Store.put]
  · intro r hr
    simp [Store.put, hr]

private theorem dirSetOut_correct (m : BridgeMove) (s : Store DirRegs 10) :
    DirCorrect (dirSetOut (moveCode m)) s 1 m := by
  obtain ⟨t, hr, hh, ho, hp⟩ := dirSetOut_runs (moveCode m) s
  exact ⟨t, hr, ⟨hh, fun r _ hn => hp r hn⟩, ho⟩

private theorem dirRead_frame (src dst : Fin DirRegs) (f : Fin 10)
    (hdst : 7 ≤ dst.val) (s : Store DirRegs 10) (addr : ℕ) (row : Fin 10 → Word)
    (hs : s.reg src = .ptr addr) (hh : s.heap.lookup addr = some row) :
    ∃ t, (dirRead src f dst).Runs s t 1 s.size ∧ DirFrame s t ∧
      t.reg dst = row f ∧ (∀ r, r ≠ dst → t.reg r = s.reg r) := by
  obtain ⟨t, hr, ht⟩ := dirRead_runs src dst f s addr row hs hh
  refine ⟨t, hr, ⟨by rw [ht], ?_⟩, ?_, ?_⟩
  · intro r hr _
    have hn : r ≠ dst := by intro he; have := congrArg Fin.val he; omega
    simp [ht, hn]
  · simp [ht]
  · intro r hn
    simp [ht, hn]

private theorem dirCall_frame {s t : Store DirRegs 10}
    (hh : t.heap = s.heap)
    (hp : ∀ r : Fin DirRegs, r.val < 20 → r ≠ dirPredOut → t.reg r = s.reg r) :
    DirFrame s t := by
  refine ⟨hh, ?_⟩
  intro r hr _
  exact hp r (by omega) (by intro he; have := congrArg Fin.val he; change r.val = 7 at this; omega)

private theorem dirOrient_test (rA rB rC : Fin DirRegs)
    (hrA : rA.val < 20) (hrB : rB.val < 20) (hrC : rC.val < 20)
    (a b c : TaggedPoint) (s : Store DirRegs 10) (addrA addrB addrC : ℕ)
    (hptrA : s.reg rA = .ptr addrA) (hptrB : s.reg rB = .ptr addrB)
    (hptrC : s.reg rC = .ptr addrC) (hone : s.reg dirOne = .scalar 1)
    (hA : TaggedPointRow s.heap addrA a) (hB : TaggedPointRow s.heap addrB b)
    (hC : TaggedPointRow s.heap addrC c) :
    ∃ t, (dirOrientCall rA rB rC).Runs s t (predClock polyOrient + 20) s.size ∧
      DirFrame s t ∧ (t.reg dirPredOut = t.reg dirOne ↔ orientResult a b c = true) ∧
      (∀ r : Fin DirRegs, r.val < 20 → r ≠ dirPredOut → t.reg r = s.reg r) := by
  obtain ⟨t, hr, hh, ho, hp⟩ :=
    dirOrientCall_runs rA rB rC hrA hrB hrC a b c s addrA addrB addrC
      hptrA hptrB hptrC hA hB hC
  refine ⟨t, hr, dirCall_frame hh hp, ?_, hp⟩
  rw [ho, hp dirOne (by decide) (by decide), hone]
  simp [orientResult, encode_eq_one_iff]


theorem dirInit_runs_regs (s : Store DirRegs 10) :
    ∃ t, dirInit.Runs s t 11 s.size ∧ t.heap = s.heap ∧
      t.reg dirNil = .nil ∧ t.reg dirZero = .scalar 0 ∧
      t.reg dirOne = .scalar 1 ∧ t.reg dirOut = .scalar 0 ∧
      t.reg dirFlagU = .scalar 0 ∧ t.reg dirFlagV = .scalar 0 ∧
      t.reg dirU = s.reg dirU ∧ t.reg dirV = s.reg dirV ∧ t.reg dirZ = s.reg dirZ := by
  let s1 := s.put dirNil .nil
  have h1 : ((Assignment.clear dirNil).routine 10).Runs s s1 1 s.size := by
    apply Assignment.runs
    simp [Assignment.eval, s1]
  let s2 := s1.put dirZero (.scalar 0)
  have h2 : ((Assignment.constant 0 dirZero).routine 10).Runs s1 s2 1 s1.size := by
    apply Assignment.runs
    simp [Assignment.eval, s2]
  let s3 := s2.put dirOne (.scalar 1)
  have h3 : ((Assignment.constant 1 dirOne).routine 10).Runs s2 s3 1 s2.size := by
    apply Assignment.runs
    simp [Assignment.eval, s3]
  let s4 := s3.put dirOut (.scalar 0)
  have h4 : ((Assignment.constant 0 dirOut).routine 10).Runs s3 s4 1 s3.size := by
    apply Assignment.runs
    simp [Assignment.eval, s4]
  let s5 := s4.put dirFlagU (.scalar 0)
  have h5 : ((Assignment.constant 0 dirFlagU).routine 10).Runs s4 s5 1 s4.size := by
    apply Assignment.runs
    simp [Assignment.eval, s5]
  let s6 := s5.put dirFlagV (.scalar 0)
  have h6 : ((Assignment.constant 0 dirFlagV).routine 10).Runs s5 s6 1 s5.size := by
    apply Assignment.runs
    simp [Assignment.eval, s6]
  have hr := Routine.seq_runs dirNil h1
    (Routine.seq_runs dirZero h2
      (Routine.seq_runs dirOne h3
        (Routine.seq_runs dirOut h4 (Routine.seq_runs dirFlagU h5 h6))))
  refine ⟨s6, ?_, rfl, ?_⟩
  · simpa only [dirInit, show s1.size = s.size from rfl,
      show s2.size = s.size from rfl, show s3.size = s.size from rfl,
      show s4.size = s.size from rfl, show s5.size = s.size from rfl, max_self] using hr
  · simp [s6, s5, s4, s3, s2, s1, Store.put,
      dirNil, dirZero, dirOne, dirOut, dirFlagU, dirFlagV, dirU, dirV, dirZ, dirReg]

def dirShadowClock : ℕ := predClock polyRayShadow + predClock polyMeetCmpX + 80

private theorem dirShadow_result {s : Store DirRegs 10} {o : Ordering}
    (ho : s.reg dirPredOut = .scalar (encode o)) (h1 : s.reg dirOne = .scalar 1) :
    DirCorrect (dirIfEq dirPredOut dirOne (dirSetOut 3) (dirSetOut 2)) s 2
      (if (o != .gt) then .leftNext else .rightPrev) := by
  by_cases he : o = .gt
  · have hh : s.reg dirPredOut = s.reg dirOne := by simp [ho, h1, he, encode]
    simpa [he, moveCode] using
      (dirIf_correct_true (Q := dirSetOut 2) hh (dirSetOut_correct .rightPrev s))
  · have hh : s.reg dirPredOut ≠ s.reg dirOne := by
      simp [ho, h1, encode_eq_one_iff, he]
    simpa [he, moveCode] using
      (dirIf_correct_false (P := dirSetOut 3) hh (dirSetOut_correct .leftNext s))

private theorem dirShadowBranch_correct
    (s : Store DirRegs 10) (addrU addrV addrZ vAddr uAddr : ℕ)
    (U V : SymNeighbors) (z : SymSep) (v u : TaggedPoint)
    (h : DirReady s addrU addrV addrZ U V z)
    (hvptr : s.reg dirPtr0 = .ptr vAddr) (huptr : s.reg dirPtr1 = .ptr uAddr)
    (hv : TaggedPointRow s.heap vAddr v) (hu : TaggedPointRow s.heap uAddr u) :
    DirCorrect dirShadowBranch s dirShadowClock
      (if shadowResult v V.point U.point u z then .leftNext else .rightPrev) := by
  cases z with
  | point zp zpAddr =>
    obtain ⟨row, hh, hk, h2, hz⟩ := h.zrow
    obtain ⟨s0, hr0, hf0, hk0, hp0⟩ :=
      dirRead_frame dirZ dirKindZ 0 (by decide) s addrZ row h.zptr hh
    obtain ⟨s1, hr1, hf1, hp1val, hp1⟩ :=
      dirRead_frame dirZ dirPtr2 1 (by decide) s0 addrZ row
        (h.transfer hf0).zptr (by simpa only [hf0.heap] using hh)
    have hfall1 := hf0.trans hf1
    have ready := h.transfer hfall1
    have ptr_dirPtr0 : s1.reg dirPtr0 = .ptr vAddr := by
      rw [hp1 dirPtr0 (by decide)]
      rw [hp0 dirPtr0 (by decide)]
      exact hvptr
    have ptr_dirPtr1 : s1.reg dirPtr1 = .ptr uAddr := by
      rw [hp1 dirPtr1 (by decide)]
      rw [hp0 dirPtr1 (by decide)]
      exact huptr
    have ptr_dirPtr2 : s1.reg dirPtr2 = .ptr zpAddr := by
      exact hp1val.trans h2
    obtain ⟨t, hcall, hhcall, hout, hpres⟩ :=
      dirShadowPtCall_runs s1 vAddr addrV addrU uAddr zpAddr
        ptr_dirPtr0 ready.vptr ready.uptr ptr_dirPtr1 ptr_dirPtr2
        (by simpa only [hfall1.heap] using hv) ready.vrow.pointRow ready.urow.pointRow
        (by simpa only [hfall1.heap] using hu) (by simpa only [hfall1.heap] using hz)
    have hfcall := dirCall_frame hhcall hpres
    have finish := dirShadow_result hout (ready.transfer hfcall).one
    have hc := dirSeq_correct hcall hfcall finish
    have hc1 := dirSeq_correct hr1 hf1 hc
    have hkind : s0.reg dirKindZ = s0.reg dirZero := by
      rw [hk0, hk, (h.transfer hf0).zero]
    have hb := dirIf_correct_true
      (Q := Routine.seq dirTmp (dirRead dirZ 1 dirPtr2)
        (Routine.seq dirTmp (dirRead dirZ 2 dirPtr3)
          (Routine.seq dirTmp (dirRead dirZ 3 dirPtr4)
            (Routine.seq dirTmp (dirRead dirZ 4 dirPtr5)
              (Routine.seq dirTmp dirShadowMeetCall
                (dirIfEq dirPredOut dirOne (dirSetOut 3) (dirSetOut 2))))))) hkind hc1
    have hall := dirSeq_correct hr0 hf0 hb
    change DirCorrect dirShadowBranch s _ _ at hall
    exact hall.mono (by dsimp [dirShadowClock]; omega)
  | meet a b c d aAddr bAddr cAddr dAddr =>
    obtain ⟨row, hh, hk, h2, h3, h4, h5, ha, hb, hc, hd⟩ := h.zrow
    obtain ⟨s0, hr0, hf0, hk0, hp0⟩ :=
      dirRead_frame dirZ dirKindZ 0 (by decide) s addrZ row h.zptr hh
    obtain ⟨s1, hr1, hf1, hp1val, hp1⟩ :=
      dirRead_frame dirZ dirPtr2 1 (by decide) s0 addrZ row
        (h.transfer hf0).zptr (by simpa only [hf0.heap] using hh)
    have hfall1 := hf0.trans hf1
    obtain ⟨s2, hr2, hf2, hp2val, hp2⟩ :=
      dirRead_frame dirZ dirPtr3 2 (by decide) s1 addrZ row
        (h.transfer hfall1).zptr (by simpa only [hf1.heap, hf0.heap] using hh)
    have hfall2 := hfall1.trans hf2
    obtain ⟨s3, hr3, hf3, hp3val, hp3⟩ :=
      dirRead_frame dirZ dirPtr4 3 (by decide) s2 addrZ row
        (h.transfer hfall2).zptr (by simpa only [hf2.heap, hf1.heap, hf0.heap] using hh)
    have hfall3 := hfall2.trans hf3
    obtain ⟨s4, hr4, hf4, hp4val, hp4⟩ :=
      dirRead_frame dirZ dirPtr5 4 (by decide) s3 addrZ row
        (h.transfer hfall3).zptr (by simpa only [hf3.heap, hf2.heap, hf1.heap, hf0.heap] using hh)
    have hfall4 := hfall3.trans hf4
    have ready := h.transfer hfall4
    have ptr_dirPtr0 : s4.reg dirPtr0 = .ptr vAddr := by
      rw [hp4 dirPtr0 (by decide)]
      rw [hp3 dirPtr0 (by decide)]
      rw [hp2 dirPtr0 (by decide)]
      rw [hp1 dirPtr0 (by decide)]
      rw [hp0 dirPtr0 (by decide)]
      exact hvptr
    have ptr_dirPtr1 : s4.reg dirPtr1 = .ptr uAddr := by
      rw [hp4 dirPtr1 (by decide)]
      rw [hp3 dirPtr1 (by decide)]
      rw [hp2 dirPtr1 (by decide)]
      rw [hp1 dirPtr1 (by decide)]
      rw [hp0 dirPtr1 (by decide)]
      exact huptr
    have ptr_dirPtr2 : s4.reg dirPtr2 = .ptr aAddr := by
      rw [hp4 dirPtr2 (by decide)]
      rw [hp3 dirPtr2 (by decide)]
      rw [hp2 dirPtr2 (by decide)]
      exact hp1val.trans h2
    have ptr_dirPtr3 : s4.reg dirPtr3 = .ptr bAddr := by
      rw [hp4 dirPtr3 (by decide)]
      rw [hp3 dirPtr3 (by decide)]
      exact hp2val.trans h3
    have ptr_dirPtr4 : s4.reg dirPtr4 = .ptr cAddr := by
      rw [hp4 dirPtr4 (by decide)]
      exact hp3val.trans h4
    have ptr_dirPtr5 : s4.reg dirPtr5 = .ptr dAddr := by
      exact hp4val.trans h5
    obtain ⟨t, hcall, hhcall, hout, hpres⟩ :=
      dirShadowMeetCall_runs s4 addrU uAddr vAddr addrV aAddr bAddr cAddr dAddr
        ready.uptr ptr_dirPtr1 ptr_dirPtr0 ready.vptr
        ptr_dirPtr2 ptr_dirPtr3 ptr_dirPtr4 ptr_dirPtr5
        ready.urow.pointRow (by simpa only [hfall4.heap] using hu)
        (by simpa only [hfall4.heap] using hv) ready.vrow.pointRow
        (by simpa only [hfall4.heap] using ha) (by simpa only [hfall4.heap] using hb)
        (by simpa only [hfall4.heap] using hc) (by simpa only [hfall4.heap] using hd)
    have hfcall := dirCall_frame hhcall hpres
    have finish := dirShadow_result hout (ready.transfer hfcall).one
    have hc := dirSeq_correct hcall hfcall finish
    have hc4 := dirSeq_correct hr4 hf4 hc
    have hc3 := dirSeq_correct hr3 hf3 hc4
    have hc2 := dirSeq_correct hr2 hf2 hc3
    have hc1 := dirSeq_correct hr1 hf1 hc2
    have hkind : s0.reg dirKindZ ≠ s0.reg dirZero := by
      rw [hk0, hk, (h.transfer hf0).zero]
      simp
    have hb := dirIf_correct_false
      (P := Routine.seq dirTmp (dirRead dirZ 1 dirPtr2)
        (Routine.seq dirTmp dirShadowPtCall
          (dirIfEq dirPredOut dirOne (dirSetOut 3) (dirSetOut 2)))) hkind hc1
    have hall := dirSeq_correct hr0 hf0 hb
    change DirCorrect dirShadowBranch s _ _ at hall
    exact hall.mono (by dsimp [dirShadowClock]; omega)


private def dirVPrevMove (bothAbove : Bool) (U V : SymNeighbors) (z : SymSep) : BridgeMove :=
  if ∃ v, V.prev = some v ∧ orientResult U.point V.point v then
    if bothAbove then
      match U.next, V.prev with
      | some u, some v => if shadowResult v V.point U.point u z then .leftNext else .rightPrev
      | _, _ => .found
    else .rightPrev
  else if bothAbove then .leftNext else .found

private def dirUNextMove (U V : SymNeighbors) (z : SymSep) : BridgeMove :=
  if ∃ u, U.next = some u ∧ orientResult U.point V.point u then
    dirVPrevMove true U V z
  else dirVPrevMove false U V z

private def dirVNextMove (U V : SymNeighbors) (z : SymSep) : BridgeMove :=
  if ∃ r, V.next = some r ∧ orientResult U.point V.point r then .rightNext
  else dirUNextMove U V z

def dirCheckVPrevClock : ℕ := predClock polyOrient + dirShadowClock + 40

def dirCheckUNextClock : ℕ := predClock polyOrient + dirCheckVPrevClock + 40

def dirCheckVNextClock : ℕ := predClock polyOrient + dirCheckUNextClock + 40

def dirClock : ℕ := predClock polyOrient + dirCheckVNextClock + 60

private theorem dirCheckVPrev_correct (bothAbove : Bool)
    (s : Store DirRegs 10) (addrU addrV addrZ : ℕ) (U V : SymNeighbors) (z : SymSep)
    (h : DirReady s addrU addrV addrZ U V z)
    (hu : bothAbove = true → ∃ u uAddr, U.next = some u ∧
      s.reg dirPtr1 = .ptr uAddr ∧ TaggedPointRow s.heap uAddr u) :
    DirCorrect (dirCheckVPrev bothAbove) s dirCheckVPrevClock
      (dirVPrevMove bothAbove U V z) := by
  obtain ⟨prevAddr, nextAddr, row, hh, hx, hy, ht, hp, hn, hprev, hnext⟩ := h.vrow
  obtain ⟨s0, hr0, hf0, hptr0, hpres0⟩ :=
    dirRead_frame dirV dirPtr0 3 (by decide) s addrV row h.vptr hh
  have ready := h.transfer hf0
  have hu0 : bothAbove = true → ∃ u uAddr, U.next = some u ∧
      s0.reg dirPtr1 = .ptr uAddr ∧ TaggedPointRow s0.heap uAddr u := by
    intro hb
    obtain ⟨u, uAddr, hnext, hptr, hrow⟩ := hu hb
    exact ⟨u, uAddr, hnext, (hpres0 dirPtr1 (by decide)).trans hptr,
      by simpa only [hf0.heap] using hrow⟩
  have hb : DirCorrect
      (dirIfEq dirPtr0 dirNil (if bothAbove then dirSetOut 2 else dirSetOut 0)
        (Routine.seq dirTmp (dirOrientCall dirU dirV dirPtr0)
          (if bothAbove then dirIfEq dirPredOut dirOne dirShadowBranch (dirSetOut 2)
           else dirIfEq dirPredOut dirOne (dirSetOut 3) (dirSetOut 0))))
      s0 (predClock polyOrient + dirShadowClock + 25) (dirVPrevMove bothAbove U V z) := by
    cases hopt : V.prev with
    | none =>
      have he : s0.reg dirPtr0 = s0.reg dirNil := by
        rw [hptr0, hp, hopt, ready.nil]
      have hc : DirCorrect (if bothAbove then dirSetOut 2 else dirSetOut 0) s0 1
          (dirVPrevMove bothAbove U V z) := by
        cases bothAbove
        · simpa [dirVPrevMove, hopt, moveCode] using dirSetOut_correct .found s0
        · simpa [dirVPrevMove, hopt, moveCode] using dirSetOut_correct .leftNext s0
      exact (dirIf_correct_true he hc).mono (by omega)
    | some v =>
      have hvptr : s0.reg dirPtr0 = .ptr prevAddr := by simpa only [hopt] using hptr0.trans hp
      have hvrow : TaggedPointRow s0.heap prevAddr v := by
        simpa only [hopt, hf0.heap] using hprev
      obtain ⟨t, hcall, hfcall, htest, hpres⟩ :=
        dirOrient_test dirU dirV dirPtr0 (by decide) (by decide) (by decide)
          U.point V.point v s0 addrU addrV prevAddr ready.uptr ready.vptr hvptr
          ready.one ready.urow.pointRow ready.vrow.pointRow hvrow
      have readyT := ready.transfer hfcall
      have hc : DirCorrect
          (if bothAbove then dirIfEq dirPredOut dirOne dirShadowBranch (dirSetOut 2)
           else dirIfEq dirPredOut dirOne (dirSetOut 3) (dirSetOut 0))
          t (dirShadowClock + 2) (dirVPrevMove bothAbove U V z) := by
        by_cases ho : orientResult U.point V.point v = true
        · have he := htest.mpr ho
          cases hb : bothAbove with
          | false =>
            have hm : dirVPrevMove false U V z = .rightPrev := by
              simp [dirVPrevMove, hopt, ho]
            simp only [Bool.false_eq_true, ite_false, hm]
            exact (dirIf_correct_true he (dirSetOut_correct .rightPrev t)).mono (by omega)
          | true =>
            obtain ⟨u, uAddr, hnextU, huptr, hurow⟩ := hu0 hb
            have huptrT : t.reg dirPtr1 = .ptr uAddr :=
              (hpres dirPtr1 (by decide) (by decide)).trans huptr
            have hvptrT : t.reg dirPtr0 = .ptr prevAddr :=
              (hpres dirPtr0 (by decide) (by decide)).trans hvptr
            have hs := dirShadowBranch_correct t addrU addrV addrZ prevAddr uAddr
              U V z v u readyT hvptrT huptrT
              (by simpa only [hfcall.heap] using hvrow)
              (by simpa only [hfcall.heap] using hurow)
            have hm : dirVPrevMove true U V z =
                (if shadowResult v V.point U.point u z then .leftNext else .rightPrev) := by
              simp [dirVPrevMove, hopt, ho, hnextU]
            simp only [ite_true, hm]
            exact (dirIf_correct_true he hs).mono (by omega)
        · have he : t.reg dirPredOut ≠ t.reg dirOne := fun he => ho (htest.mp he)
          have hm : dirVPrevMove bothAbove U V z =
              (if bothAbove then .leftNext else .found) := by
            simp [dirVPrevMove, hopt, ho]
          rw [hm]
          cases bothAbove
          · simp only [Bool.false_eq_true, ite_false]
            exact (dirIf_correct_false he (dirSetOut_correct .found t)).mono (by omega)
          · simp only [ite_true]
            exact (dirIf_correct_false he (dirSetOut_correct .leftNext t)).mono (by omega)
      have hseq := dirSeq_correct hcall hfcall hc
      have hne : s0.reg dirPtr0 ≠ s0.reg dirNil := by rw [hvptr, ready.nil]; simp
      exact (dirIf_correct_false hne hseq).mono (by omega)
  have hall := dirSeq_correct hr0 hf0 hb
  change DirCorrect (dirCheckVPrev bothAbove) s _ _ at hall
  exact hall.mono (by dsimp [dirCheckVPrevClock]; omega)


private theorem dirCheckUNext_correct
    (s : Store DirRegs 10) (addrU addrV addrZ : ℕ) (U V : SymNeighbors) (z : SymSep)
    (h : DirReady s addrU addrV addrZ U V z) :
    DirCorrect dirCheckUNext s dirCheckUNextClock (dirUNextMove U V z) := by
  obtain ⟨prevAddr, nextAddr, row, hh, hx, hy, ht, hp, hn, hprev, hnext⟩ := h.urow
  obtain ⟨vPrevAddr, vNextAddr, vrow, hvh, hvx, hvy, hvt, hvp, hvn, hvprev, hvnext⟩ := h.vrow
  obtain ⟨s0, hr0, hf0, hptr1, hpres0⟩ :=
    dirRead_frame dirU dirPtr1 4 (by decide) s addrU row h.uptr hh
  obtain ⟨s1, hr1, hf1, hptr0, hpres1⟩ :=
    dirRead_frame dirV dirPtr0 3 (by decide) s0 addrV vrow
      (h.transfer hf0).vptr (by simpa only [hf0.heap] using hvh)
  have hfall := hf0.trans hf1
  have ready := h.transfer hfall
  have hptr : s1.reg dirPtr1 = row 4 := (hpres1 dirPtr1 (by decide)).trans hptr1
  have hb : DirCorrect
      (dirIfEq dirPtr1 dirNil (dirCheckVPrev false)
        (Routine.seq dirTmp (dirOrientCall dirU dirV dirPtr1)
          (dirIfEq dirPredOut dirOne (dirCheckVPrev true) (dirCheckVPrev false))))
      s1 (predClock polyOrient + dirCheckVPrevClock + 25) (dirUNextMove U V z) := by
    cases hopt : U.next with
    | none =>
      have he : s1.reg dirPtr1 = s1.reg dirNil := by rw [hptr, hn, hopt, ready.nil]
      have hc := dirCheckVPrev_correct false s1 addrU addrV addrZ U V z ready (by simp)
      have hm : dirUNextMove U V z = dirVPrevMove false U V z := by
        simp [dirUNextMove, hopt]
      rw [hm]
      exact (dirIf_correct_true he hc).mono (by omega)
    | some u =>
      have huptr : s1.reg dirPtr1 = .ptr nextAddr := by simpa only [hopt] using hptr.trans hn
      have hurow : TaggedPointRow s1.heap nextAddr u := by
        simpa only [hopt, hfall.heap] using hnext
      obtain ⟨t, hcall, hfcall, htest, hpres⟩ :=
        dirOrient_test dirU dirV dirPtr1 (by decide) (by decide) (by decide)
          U.point V.point u s1 addrU addrV nextAddr ready.uptr ready.vptr huptr
          ready.one ready.urow.pointRow ready.vrow.pointRow hurow
      have readyT := ready.transfer hfcall
      have hc : DirCorrect
          (dirIfEq dirPredOut dirOne (dirCheckVPrev true) (dirCheckVPrev false))
          t (dirCheckVPrevClock + 1) (dirUNextMove U V z) := by
        by_cases ho : orientResult U.point V.point u = true
        · have hnextT : ∃ u uAddr, U.next = some u ∧ t.reg dirPtr1 = .ptr uAddr ∧
              TaggedPointRow t.heap uAddr u :=
            ⟨u, nextAddr, hopt, (hpres dirPtr1 (by decide) (by decide)).trans huptr,
              by simpa only [hfcall.heap] using hurow⟩
          have hv := dirCheckVPrev_correct true t addrU addrV addrZ U V z readyT
            (fun _ => hnextT)
          have hm : dirUNextMove U V z = dirVPrevMove true U V z := by
            simp [dirUNextMove, hopt, ho]
          rw [hm]
          exact dirIf_correct_true (htest.mpr ho) hv
        · have hv := dirCheckVPrev_correct false t addrU addrV addrZ U V z readyT (by simp)
          have he : t.reg dirPredOut ≠ t.reg dirOne := fun he => ho (htest.mp he)
          have hm : dirUNextMove U V z = dirVPrevMove false U V z := by
            simp [dirUNextMove, hopt, ho]
          rw [hm]
          exact dirIf_correct_false he hv
      have hcseq := dirSeq_correct hcall hfcall hc
      have he : s1.reg dirPtr1 ≠ s1.reg dirNil := by rw [huptr, ready.nil]; simp
      exact (dirIf_correct_false he hcseq).mono (by omega)
  have hall := dirSeq_correct hr0 hf0 (dirSeq_correct hr1 hf1 hb)
  change DirCorrect dirCheckUNext s _ _ at hall
  exact hall.mono (by dsimp [dirCheckUNextClock]; omega)

private theorem dirCheckVNext_correct
    (s : Store DirRegs 10) (addrU addrV addrZ : ℕ) (U V : SymNeighbors) (z : SymSep)
    (h : DirReady s addrU addrV addrZ U V z) :
    DirCorrect dirCheckVNext s dirCheckVNextClock (dirVNextMove U V z) := by
  obtain ⟨prevAddr, nextAddr, row, hh, hx, hy, ht, hp, hn, hprev, hnext⟩ := h.vrow
  obtain ⟨s0, hr0, hf0, hptr0, hpres0⟩ :=
    dirRead_frame dirV dirPtr0 4 (by decide) s addrV row h.vptr hh
  have ready := h.transfer hf0
  have hb : DirCorrect
      (dirIfEq dirPtr0 dirNil dirCheckUNext
        (Routine.seq dirTmp (dirOrientCall dirU dirV dirPtr0)
          (dirIfEq dirPredOut dirOne (dirSetOut 4) dirCheckUNext)))
      s0 (predClock polyOrient + dirCheckUNextClock + 25) (dirVNextMove U V z) := by
    cases hopt : V.next with
    | none =>
      have he : s0.reg dirPtr0 = s0.reg dirNil := by rw [hptr0, hn, hopt, ready.nil]
      have hc := dirCheckUNext_correct s0 addrU addrV addrZ U V z ready
      have hm : dirVNextMove U V z = dirUNextMove U V z := by simp [dirVNextMove, hopt]
      rw [hm]
      exact (dirIf_correct_true he hc).mono (by omega)
    | some r =>
      have hrptr : s0.reg dirPtr0 = .ptr nextAddr := by simpa only [hopt] using hptr0.trans hn
      have hrrow : TaggedPointRow s0.heap nextAddr r := by
        simpa only [hopt, hf0.heap] using hnext
      obtain ⟨t, hcall, hfcall, htest, hpres⟩ :=
        dirOrient_test dirU dirV dirPtr0 (by decide) (by decide) (by decide)
          U.point V.point r s0 addrU addrV nextAddr ready.uptr ready.vptr hrptr
          ready.one ready.urow.pointRow ready.vrow.pointRow hrrow
      have hc : DirCorrect (dirIfEq dirPredOut dirOne (dirSetOut 4) dirCheckUNext)
          t (dirCheckUNextClock + 2) (dirVNextMove U V z) := by
        by_cases ho : orientResult U.point V.point r = true
        · have hm : dirVNextMove U V z = .rightNext := by simp [dirVNextMove, hopt, ho]
          rw [hm]
          exact (dirIf_correct_true (htest.mpr ho) (dirSetOut_correct .rightNext t)).mono (by omega)
        · have hm : dirVNextMove U V z = dirUNextMove U V z := by
            simp [dirVNextMove, hopt, ho]
          have he : t.reg dirPredOut ≠ t.reg dirOne := fun he => ho (htest.mp he)
          rw [hm]
          exact (dirIf_correct_false he
            (dirCheckUNext_correct t addrU addrV addrZ U V z (ready.transfer hfcall))).mono (by omega)
      have hcseq := dirSeq_correct hcall hfcall hc
      have he : s0.reg dirPtr0 ≠ s0.reg dirNil := by rw [hrptr, ready.nil]; simp
      exact (dirIf_correct_false he hcseq).mono (by omega)
  have hall := dirSeq_correct hr0 hf0 hb
  change DirCorrect dirCheckVNext s _ _ at hall
  exact hall.mono (by dsimp [dirCheckVNextClock]; omega)

theorem directionRoutine_runs
    (s : Store DirRegs 10) (addrU addrV addrZ : ℕ) (U V : SymNeighbors) (z : SymSep)
    (hUptr : s.reg dirU = .ptr addrU) (hVptr : s.reg dirV = .ptr addrV)
    (hZptr : s.reg dirZ = .ptr addrZ)
    (hUrow : SearchNeighborsRow s.heap addrU U)
    (hVrow : SearchNeighborsRow s.heap addrV V) (hZrow : SymSepRow s.heap addrZ z) :
    ∃ t, directionRoutine.Runs s t dirClock s.size ∧
      t.heap = s.heap ∧ t.reg dirOut = .scalar (moveCode (directionSym U V z)) ∧
      t.reg dirU = .ptr addrU ∧ t.reg dirV = .ptr addrV ∧ t.reg dirZ = .ptr addrZ := by
  obtain ⟨s0, hr0, hh0, hn0, hz0, ho0, hout0, hfu0, hfv0, hu0, hv0, hzp0⟩ :=
    dirInit_runs_regs s
  have h : DirReady s0 addrU addrV addrZ U V z :=
    ⟨hu0.trans hUptr, hv0.trans hVptr, hzp0.trans hZptr, hn0, hz0, ho0,
      by simpa only [hh0] using hUrow, by simpa only [hh0] using hVrow,
      by simpa only [hh0] using hZrow⟩
  obtain ⟨prevAddr, nextAddr, row, hh, hx, hy, ht, hp, hn, hprev, hnext⟩ := h.urow
  obtain ⟨s1, hr1, hf1, hptr0, hpres1⟩ :=
    dirRead_frame dirU dirPtr0 3 (by decide) s0 addrU row h.uptr hh
  have ready := h.transfer hf1
  have hb : DirCorrect
      (dirIfEq dirPtr0 dirNil dirCheckVNext
        (Routine.seq dirTmp (dirOrientCall dirPtr0 dirU dirV)
          (dirIfEq dirPredOut dirOne (dirSetOut 1) dirCheckVNext)))
      s1 (predClock polyOrient + dirCheckVNextClock + 25) (directionSym U V z) := by
    cases hopt : U.prev with
    | none =>
      have he : s1.reg dirPtr0 = s1.reg dirNil := by rw [hptr0, hp, hopt, ready.nil]
      have hc := dirCheckVNext_correct s1 addrU addrV addrZ U V z ready
      have hm : directionSym U V z = dirVNextMove U V z := by
        simp [directionSym, hopt, dirVNextMove, dirUNextMove, dirVPrevMove]
        split_ifs <;> rfl
      rw [hm]
      exact (dirIf_correct_true he hc).mono (by omega)
    | some l =>
      have hlptr : s1.reg dirPtr0 = .ptr prevAddr := by simpa only [hopt] using hptr0.trans hp
      have hlrow : TaggedPointRow s1.heap prevAddr l := by
        simpa only [hopt, hf1.heap] using hprev
      obtain ⟨t, hcall, hfcall, htest, hpres⟩ :=
        dirOrient_test dirPtr0 dirU dirV (by decide) (by decide) (by decide)
          l U.point V.point s1 prevAddr addrU addrV hlptr ready.uptr ready.vptr
          ready.one hlrow ready.urow.pointRow ready.vrow.pointRow
      have hc : DirCorrect (dirIfEq dirPredOut dirOne (dirSetOut 1) dirCheckVNext)
          t (dirCheckVNextClock + 2) (directionSym U V z) := by
        by_cases ho : orientResult l U.point V.point = true
        · have hm : directionSym U V z = .leftPrev := by simp [directionSym, hopt, ho]
          rw [hm]
          exact (dirIf_correct_true (htest.mpr ho) (dirSetOut_correct .leftPrev t)).mono (by omega)
        · have hm : directionSym U V z = dirVNextMove U V z := by
            simp [directionSym, hopt, ho, dirVNextMove, dirUNextMove, dirVPrevMove]
            split_ifs <;> rfl
          have he : t.reg dirPredOut ≠ t.reg dirOne := fun he => ho (htest.mp he)
          rw [hm]
          exact (dirIf_correct_false he
            (dirCheckVNext_correct t addrU addrV addrZ U V z (ready.transfer hfcall))).mono (by omega)
      have hcseq := dirSeq_correct hcall hfcall hc
      have he : s1.reg dirPtr0 ≠ s1.reg dirNil := by rw [hlptr, ready.nil]; simp
      exact (dirIf_correct_false he hcseq).mono (by omega)
  obtain ⟨t, hrun, hframe, hout⟩ := dirSeq_correct hr1 hf1 hb
  refine ⟨t, ?_, hframe.heap.trans hh0, hout, ?_, ?_, ?_⟩
  · have hsz : s0.size = s.size := congrArg (fun heap => heap.keys.card) hh0
    have hall := Routine.seq_runs dirTmp hr0 hrun
    rw [hsz, max_self] at hall
    change directionRoutine.Runs s t _ _ at hall
    exact hall.mono (by dsimp [dirClock]; omega) le_rfl
  · exact (hframe.regs dirU (by decide) (by decide)).trans h.uptr
  · exact (hframe.regs dirV (by decide) (by decide)).trans h.vptr
  · exact (hframe.regs dirZ (by decide) (by decide)).trans h.zptr

/-! ### Symbolic Search Chain and Loop Agreement -/

structure SymSearchChain where
  length : ℕ
  node : ℕ → SymNeighbors

def SymSearchChain.evalNode (C : SymSearchChain) (i : ℕ) (t : Params) : DCH.Merger.Neighbors :=
  (C.node i).eval t

def SymSearchChain.pointsIn (C : SymSearchChain) (U_pool : Finset Point) : Prop :=
  ∀ i < C.length, ∀ p ∈ (C.node i).points, p ∈ activePool U_pool

structure SymSearchChain.MatchesAt (C : SymSearchChain) (t : Params) {S : Finset Point}
    (E : SearchChain S) : Prop where
  length_eq : E.length = C.length
  node_eq : ∀ i < C.length, E.node i = (C.node i).eval t

def SymSearchChain.toSearchChain (C : SymSearchChain) (t : Params) (S : Finset Point)
    (hvalid : ∀ i < C.length, ((C.node i).eval t).Valid S)
    (hordered : ∀ i < C.length, ∀ j < C.length,
      i < j ↔ ((C.node i).eval t).point.1 < ((C.node j).eval t).point.1)
    (hall : ∀ p ∈ upperVertices S, ∃ i < C.length, ((C.node i).eval t).point = p) :
    SearchChain S :=
  ⟨C.length, fun i => (C.node i).eval t, hvalid, hordered, hall⟩

def symBridgeLoop (A B : SymSearchChain) (z : SymSep) (jump : Bypasses) :
    ℕ → SearchPosition → Option SearchResult
  | 0, _ => none
  | fuel + 1, st =>
      match (directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z).step with
      | none => some ⟨st, [], 1⟩
      | some (side, forward) => do
          let r ← symBridgeLoop A B z jump fuel (st.move side forward jump)
          return ⟨r.final, st.source side :: r.departures, r.tests + 1⟩

def SymBridgeTarget (A B : SymSearchChain) (z : SymSep) (gi gj : ℕ) : Prop :=
  ∀ i < A.length, ∀ j < B.length, ∀ side forward,
    (directionSym (A.node i) (B.node j) z).step = some (side, forward) →
    if side then (if forward then j < gj else gj < j)
    else (if forward then i < gi else gi < i)

private theorem symBridgeLoop_tests_pos {A B : SymSearchChain} {z : SymSep} {jump : Bypasses}
    {fuel : ℕ} {st : SearchPosition} {r : SearchResult}
    (h : symBridgeLoop A B z jump fuel st = some r) : 1 ≤ r.tests := by
  cases fuel with
  | zero => simp [symBridgeLoop] at h
  | succ fuel =>
    unfold symBridgeLoop at h
    cases hm : (directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z).step with
    | none =>
      rw [hm] at h
      obtain rfl := Option.some.inj h
      exact le_rfl
    | some pair =>
      rw [hm] at h
      cases hrec : symBridgeLoop A B z jump fuel (st.move pair.1 pair.2 jump) with
      | none => simp [hrec] at h
      | some r' =>
        simp [hrec] at h
        obtain rfl := h
        dsimp only
        omega

theorem symBridgeLoop_final_valid {A B : SymSearchChain} {z : SymSep} {jump : Bypasses}
    {gi gj : ℕ} (htarget : SymBridgeTarget A B z gi gj)
    {fuel : ℕ} {st : SearchPosition} {r : SearchResult}
    (hval : st.Valid A.length B.length gi gj)
    (hloop : symBridgeLoop A B z jump fuel st = some r) :
    r.final.Valid A.length B.length gi gj := by
  induction fuel generalizing st r with
  | zero => simp [symBridgeLoop] at hloop
  | succ fuel ih =>
    unfold symBridgeLoop at hloop
    cases hm : (directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z).step with
    | none =>
      rw [hm] at hloop
      obtain rfl := Option.some.inj hloop
      exact hval
    | some pair =>
      obtain ⟨side, forward⟩ := pair
      rw [hm] at hloop
      have hi : st.left.atIndex < A.length := hval.1.2.trans_le hval.2.2.1
      have hj : st.right.atIndex < B.length := hval.2.2.2.1.2.trans_le hval.2.2.2.2.2
      have hdir := htarget st.left.atIndex hi st.right.atIndex hj side forward hm
      have hval' := (st.move_spec hval side forward jump hdir).1
      cases hrec : symBridgeLoop A B z jump fuel (st.move side forward jump) with
      | none => simp [hrec] at hloop
      | some r' =>
        simp [hrec] at hloop
        have hres := ih hval' hrec
        obtain rfl := hloop
        exact hres

theorem symBridgeTarget_of_eval {t : Params} {U V : Finset Point}
    {A B : SymSearchChain} {z : SymSep}
    {A_eval : SearchChain U} {B_eval : SearchChain V}
    (hA : A.MatchesAt t A_eval) (hB : B.MatchesAt t B_eval)
    (left : ∀ x ∈ U, x.1 < z.evalX t) (right : ∀ x ∈ V, z.evalX t < x.1)
    {gi gj : ℕ} {s_t : ℝ} (hgi : gi < A.length) (hgj : gj < B.length)
    (hgoal : BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t)
    (hdir : ∀ i < A.length, ∀ j < B.length,
      directionSym (A.node i) (B.node j) z =
        DCH.Merger.direction ((A.node i).eval t) ((B.node j).eval t) (z.evalX t)) :
    SymBridgeTarget A B z gi gj := by
  intro i hi j hj side forward hstep
  have hstep' : (DCH.Merger.direction (A_eval.node i) (B_eval.node j) (z.evalX t)).step =
      some (side, forward) := by
    rw [hA.node_eq i hi, hB.node_eq j hj, ← hdir i hi j hj]
    exact hstep
  let st : SearchPosition := ⟨⟨0, i, A_eval.length⟩, ⟨0, j, B_eval.length⟩⟩
  have hst : st.Valid A_eval.length B_eval.length gi gj := by
    refine ⟨⟨Nat.zero_le _, ?_⟩, ⟨Nat.zero_le _, ?_⟩, le_rfl,
      ⟨Nat.zero_le _, ?_⟩, ⟨Nat.zero_le _, ?_⟩, le_rfl⟩
    · simpa only [st, hA.length_eq] using hi
    · simpa only [st, hA.length_eq] using hgi
    · simpa only [st, hB.length_eq] using hj
    · simpa only [st, hB.length_eq] using hgj
  exact DCH.Merger.search_step_towards A_eval B_eval left right hgoal hst hstep'

theorem symBridgeLoop_eq_bridgeLoop_at {t : Params} {U V : Finset Point}
    {A B : SymSearchChain} {z : SymSep}
    (A_eval : SearchChain U) (B_eval : SearchChain V)
    (hA : A.MatchesAt t A_eval) (hB : B.MatchesAt t B_eval)
    (left : ∀ x ∈ U, x.1 < z.evalX t) (right : ∀ x ∈ V, z.evalX t < x.1)
    (jump : Bypasses) {gi gj : ℕ} {s_t : ℝ}
    (hgoal : BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t)
    (hdir : ∀ i < A.length, ∀ j < B.length,
      directionSym (A.node i) (B.node j) z =
        DCH.Merger.direction ((A.node i).eval t) ((B.node j).eval t) (z.evalX t))
    (fuel : ℕ) (st : SearchPosition) (hval : st.Valid A.length B.length gi gj) :
    symBridgeLoop A B z jump fuel st = bridgeLoop A_eval B_eval (z.evalX t) jump fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    have hi : st.left.atIndex < A.length := hval.1.2.trans_le hval.2.2.1
    have hj : st.right.atIndex < B.length := hval.2.2.2.1.2.trans_le hval.2.2.2.2.2
    have hdir_eq : directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z =
        DCH.Merger.direction (A_eval.node st.left.atIndex) (B_eval.node st.right.atIndex)
          (z.evalX t) := by
      rw [hdir _ hi _ hj, ← hA.node_eq _ hi, ← hB.node_eq _ hj]
    unfold symBridgeLoop bridgeLoop
    rw [hdir_eq]
    cases hm : (DCH.Merger.direction (A_eval.node st.left.atIndex)
        (B_eval.node st.right.atIndex) (z.evalX t)).step with
    | none => rfl
    | some pair =>
      obtain ⟨side, forward⟩ := pair
      have hvalE : st.Valid A_eval.length B_eval.length gi gj := by
        simpa only [hA.length_eq, hB.length_eq] using hval
      have htoward := DCH.Merger.search_step_towards A_eval B_eval left right hgoal hvalE hm
      have hval' := (st.move_spec hval side forward jump htoward).1
      dsimp only
      rw [ih (st.move side forward jump) hval']

theorem directionSym_chain_agrees (U_pool : Finset Point) (A B : SymSearchChain) (z : SymSep)
    (hApool : A.pointsIn U_pool) (hBpool : B.pointsIn U_pool)
    (hzpool : ∀ p ∈ z.points, p ∈ activePool U_pool) :
    ∀ᶠ t in PerturbCmp.levels,
      ∀ {U V : Finset Point} (A_eval : SearchChain U) (B_eval : SearchChain V),
        A.MatchesAt t A_eval → B.MatchesAt t B_eval →
        (∀ x ∈ U, x.1 < z.evalX t) → (∀ x ∈ V, z.evalX t < x.1) →
        z.denomNeZero t →
        ∀ i < A.length, ∀ j < B.length,
          directionSym (A.node i) (B.node j) z =
            DCH.Merger.direction ((A.node i).eval t) ((B.node j).eval t) (z.evalX t) := by
  have hfin : ∀ idx : Fin A.length × Fin B.length,
      ∀ᶠ t in PerturbCmp.levels,
        ((A.node idx.1.val).point.eval t).1 < ((B.node idx.2.val).point.eval t).1 →
        (∀ l, (A.node idx.1.val).prev = some l →
          (l.eval t).1 < ((A.node idx.1.val).point.eval t).1) →
        (∀ u, (A.node idx.1.val).next = some u →
          ((A.node idx.1.val).point.eval t).1 < (u.eval t).1) →
        (∀ v, (B.node idx.2.val).prev = some v →
          (v.eval t).1 < ((B.node idx.2.val).point.eval t).1) →
        (∀ r, (B.node idx.2.val).next = some r →
          ((B.node idx.2.val).point.eval t).1 < (r.eval t).1) →
        z.denomNeZero t →
        directionSym (A.node idx.1.val) (B.node idx.2.val) z =
          DCH.Merger.direction ((A.node idx.1.val).eval t) ((B.node idx.2.val).eval t)
            (z.evalX t) := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ =>
    directionSym_agrees U_pool (A.node i) (B.node j) z (hApool i hi) (hBpool j hj) hzpool
  filter_upwards [Filter.eventually_all.mpr hfin] with t ht
  intro U V A_eval B_eval hA hB left right hzden i hi j hj
  have hAi : ((A.node i).eval t).Valid U := by
    rw [← hA.node_eq i hi]
    exact A_eval.valid i (hA.length_eq.symm ▸ hi)
  have hBj : ((B.node j).eval t).Valid V := by
    rw [← hB.node_eq j hj]
    exact B_eval.valid j (hB.length_eq.symm ▸ hj)
  have hUV : ((A.node i).point.eval t).1 < ((B.node j).point.eval t).1 :=
    (left _ (upperVertices_subset U hAi.vertex)).trans
      (right _ (upperVertices_subset V hBj.vertex))
  have hUp : ∀ l, (A.node i).prev = some l → (l.eval t).1 < ((A.node i).point.eval t).1 := by
    intro l hl
    have hok := hAi.prev_ok
    simp only [SymNeighbors.eval, hl, Option.map_some] at hok
    exact hok.2.2.1
  have hUn : ∀ u, (A.node i).next = some u → ((A.node i).point.eval t).1 < (u.eval t).1 := by
    intro u hu
    have hok := hAi.next_ok
    simp only [SymNeighbors.eval, hu, Option.map_some] at hok
    exact hok.2.2.1
  have hVp : ∀ v, (B.node j).prev = some v → (v.eval t).1 < ((B.node j).point.eval t).1 := by
    intro v hv
    have hok := hBj.prev_ok
    simp only [SymNeighbors.eval, hv, Option.map_some] at hok
    exact hok.2.2.1
  have hVn : ∀ r, (B.node j).next = some r → ((B.node j).point.eval t).1 < (r.eval t).1 := by
    intro r hr
    have hok := hBj.next_ok
    simp only [SymNeighbors.eval, hr, Option.map_some] at hok
    exact hok.2.2.1
  exact ht (⟨i, hi⟩, ⟨j, hj⟩) hUV hUp hUn hVp hVn hzden

theorem symBridgeLoop_agrees (U_pool : Finset Point) (A B : SymSearchChain) (z : SymSep)
    (hApool : A.pointsIn U_pool) (hBpool : B.pointsIn U_pool)
    (hzpool : ∀ p ∈ z.points, p ∈ activePool U_pool) :
    ∀ᶠ t in PerturbCmp.levels,
      ∀ {U V : Finset Point} (A_eval : SearchChain U) (B_eval : SearchChain V),
        A.MatchesAt t A_eval → B.MatchesAt t B_eval →
        (∀ x ∈ U, x.1 < z.evalX t) → (∀ x ∈ V, z.evalX t < x.1) →
        z.denomNeZero t →
        ∀ (jump : Bypasses) {gi gj : ℕ} {s_t : ℝ},
          BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t →
          ∀ (fuel : ℕ) (st : SearchPosition),
            st.Valid A.length B.length gi gj →
            symBridgeLoop A B z jump fuel st =
              bridgeLoop A_eval B_eval (z.evalX t) jump fuel st := by
  filter_upwards [directionSym_chain_agrees U_pool A B z hApool hBpool hzpool] with t hdir
  intro U V A_eval B_eval hA hB left right hzden jump gi gj s_t hgoal fuel st hval
  exact symBridgeLoop_eq_bridgeLoop_at A_eval B_eval hA hB left right jump hgoal
    (hdir A_eval B_eval hA hB left right hzden) fuel st hval

/-! ### Physical Representation of Search Chains at `F = 10` -/

structure SearchChainStored (h : HeapFrame.Rows 10) (addr : ℕ → ℕ)
    (C : SymSearchChain) (jump : ℕ → Bool → Option ℕ) : Prop where
  nodeRow : ∀ i < C.length, ∃ row,
    h.lookup (addr i) = some row ∧
    row 0 = .scalar (C.node i).point.pt.1 ∧
    row 1 = .scalar (C.node i).point.pt.2 ∧
    row 2 = .scalar ((C.node i).point.tag.code : ℝ) ∧
    row 3 = (if i = 0 then .nil else .ptr (addr (i - 1))) ∧
    row 4 = (if i + 1 = C.length then .nil else .ptr (addr (i + 1))) ∧
    row 5 = .scalar (i : ℝ) ∧
    row 6 = (match jump i false with | none => .nil | some j => .ptr (addr j)) ∧
    row 7 = (match jump i true with | none => .nil | some j => .ptr (addr j))
  prev_eq : ∀ i < C.length,
    (C.node i).prev = if i = 0 then none else some (C.node (i - 1)).point
  next_eq : ∀ i < C.length,
    (C.node i).next = if i + 1 = C.length then none else some (C.node (i + 1)).point
  jump_lt : ∀ i < C.length, ∀ dir j, jump i dir = some j → j < C.length

theorem SearchChainStored.pointRow {h : HeapFrame.Rows 10} {addr : ℕ → ℕ}
    {C : SymSearchChain} {jump : ℕ → Bool → Option ℕ}
    (hC : SearchChainStored h addr C jump) {i : ℕ} (hi : i < C.length) :
    TaggedPointRow h (addr i) (C.node i).point := by
  obtain ⟨row, hlk, h0, h1, h2, _⟩ := hC.nodeRow i hi
  exact ⟨row, hlk, h0, h1, h2⟩

theorem SearchChainStored.neighborsRow {h : HeapFrame.Rows 10} {addr : ℕ → ℕ}
    {C : SymSearchChain} {jump : ℕ → Bool → Option ℕ}
    (hC : SearchChainStored h addr C jump) {i : ℕ} (hi : i < C.length) :
    SearchNeighborsRow h (addr i) (C.node i) := by
  obtain ⟨row, hlk, h0, h1, h2, h3, h4, _⟩ := hC.nodeRow i hi
  have hprev := hC.prev_eq i hi
  have hnext := hC.next_eq i hi
  refine ⟨addr (i - 1), addr (i + 1), row, hlk, h0, h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [hprev, h3]
    split_ifs <;> rfl
  · rw [hnext, h4]
    split_ifs <;> rfl
  · rw [hprev]
    split_ifs with h0i
    · trivial
    · exact hC.pointRow (by omega)
  · rw [hnext]
    split_ifs with hni
    · trivial
    · exact hC.pointRow (by omega)

/-! ### Physical Bridge-Search Registers and Routines -/

abbrev SearchExtraRegs : ℕ := 16
abbrev SearchRegs : ℕ := DirRegs + SearchExtraRegs

def srU : Fin SearchRegs := Fin.castAdd SearchExtraRegs dirU
def srV : Fin SearchRegs := Fin.castAdd SearchExtraRegs dirV
def srZ : Fin SearchRegs := Fin.castAdd SearchExtraRegs dirZ
def srOut : Fin SearchRegs := Fin.castAdd SearchExtraRegs dirOut

def srULo : Fin SearchRegs := Fin.natAdd DirRegs ⟨0, by decide⟩
def srUHi : Fin SearchRegs := Fin.natAdd DirRegs ⟨1, by decide⟩
def srVLo : Fin SearchRegs := Fin.natAdd DirRegs ⟨2, by decide⟩
def srVHi : Fin SearchRegs := Fin.natAdd DirRegs ⟨3, by decide⟩
def srNil : Fin SearchRegs := Fin.natAdd DirRegs ⟨4, by decide⟩
def srZero : Fin SearchRegs := Fin.natAdd DirRegs ⟨5, by decide⟩
def srOne : Fin SearchRegs := Fin.natAdd DirRegs ⟨6, by decide⟩
def srTwo : Fin SearchRegs := Fin.natAdd DirRegs ⟨7, by decide⟩
def srThree : Fin SearchRegs := Fin.natAdd DirRegs ⟨8, by decide⟩
def srFour : Fin SearchRegs := Fin.natAdd DirRegs ⟨9, by decide⟩
def srCurIdx : Fin SearchRegs := Fin.natAdd DirRegs ⟨10, by decide⟩
def srJmp : Fin SearchRegs := Fin.natAdd DirRegs ⟨11, by decide⟩
def srJmpIdx : Fin SearchRegs := Fin.natAdd DirRegs ⟨12, by decide⟩
def srTmp : Fin SearchRegs := Fin.natAdd DirRegs ⟨13, by decide⟩

private theorem castAdd_ne_natAdd {R K : ℕ} (a : Fin R) (b : Fin K) :
    Fin.castAdd K a ≠ Fin.natAdd R b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem natAdd_ne_natAdd {R K : ℕ} {a b : Fin K} (h : a ≠ b) :
    Fin.natAdd R a ≠ Fin.natAdd R b := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [Fin.val_natAdd] at hv
  exact h (Fin.ext (by omega))

private theorem castAdd_ne_castAdd {R K : ℕ} {a b : Fin R} (h : a.val ≠ b.val) :
    Fin.castAdd K a ≠ Fin.castAdd K b := by
  intro heq
  exact h (congrArg Fin.val (Fin.castAdd_inj.mp heq))

structure WindowMoveRegs (rCur rLo rHi : Fin SearchRegs) : Prop where
  cur_ne_lo : rCur ≠ rLo
  cur_ne_hi : rCur ≠ rHi
  lo_ne_hi : rLo ≠ rHi
  cur_ne_curIdx : rCur ≠ srCurIdx
  cur_ne_jmp : rCur ≠ srJmp
  cur_ne_jmpIdx : rCur ≠ srJmpIdx
  cur_ne_nil : rCur ≠ srNil
  cur_ne_one : rCur ≠ srOne
  lo_ne_curIdx : rLo ≠ srCurIdx
  lo_ne_jmp : rLo ≠ srJmp
  lo_ne_jmpIdx : rLo ≠ srJmpIdx
  lo_ne_nil : rLo ≠ srNil
  lo_ne_one : rLo ≠ srOne
  hi_ne_curIdx : rHi ≠ srCurIdx
  hi_ne_jmp : rHi ≠ srJmp
  hi_ne_jmpIdx : rHi ≠ srJmpIdx
  hi_ne_nil : rHi ≠ srNil
  hi_ne_one : rHi ≠ srOne

theorem windowMoveRegs_left : WindowMoveRegs srU srULo srUHi where
  cur_ne_lo := castAdd_ne_natAdd _ _
  cur_ne_hi := castAdd_ne_natAdd _ _
  lo_ne_hi := natAdd_ne_natAdd (by decide)
  cur_ne_curIdx := castAdd_ne_natAdd _ _
  cur_ne_jmp := castAdd_ne_natAdd _ _
  cur_ne_jmpIdx := castAdd_ne_natAdd _ _
  cur_ne_nil := castAdd_ne_natAdd _ _
  cur_ne_one := castAdd_ne_natAdd _ _
  lo_ne_curIdx := natAdd_ne_natAdd (by decide)
  lo_ne_jmp := natAdd_ne_natAdd (by decide)
  lo_ne_jmpIdx := natAdd_ne_natAdd (by decide)
  lo_ne_nil := natAdd_ne_natAdd (by decide)
  lo_ne_one := natAdd_ne_natAdd (by decide)
  hi_ne_curIdx := natAdd_ne_natAdd (by decide)
  hi_ne_jmp := natAdd_ne_natAdd (by decide)
  hi_ne_jmpIdx := natAdd_ne_natAdd (by decide)
  hi_ne_nil := natAdd_ne_natAdd (by decide)
  hi_ne_one := natAdd_ne_natAdd (by decide)

theorem windowMoveRegs_right : WindowMoveRegs srV srVLo srVHi where
  cur_ne_lo := castAdd_ne_natAdd _ _
  cur_ne_hi := castAdd_ne_natAdd _ _
  lo_ne_hi := natAdd_ne_natAdd (by decide)
  cur_ne_curIdx := castAdd_ne_natAdd _ _
  cur_ne_jmp := castAdd_ne_natAdd _ _
  cur_ne_jmpIdx := castAdd_ne_natAdd _ _
  cur_ne_nil := castAdd_ne_natAdd _ _
  cur_ne_one := castAdd_ne_natAdd _ _
  lo_ne_curIdx := natAdd_ne_natAdd (by decide)
  lo_ne_jmp := natAdd_ne_natAdd (by decide)
  lo_ne_jmpIdx := natAdd_ne_natAdd (by decide)
  lo_ne_nil := natAdd_ne_natAdd (by decide)
  lo_ne_one := natAdd_ne_natAdd (by decide)
  hi_ne_curIdx := natAdd_ne_natAdd (by decide)
  hi_ne_jmp := natAdd_ne_natAdd (by decide)
  hi_ne_jmpIdx := natAdd_ne_natAdd (by decide)
  hi_ne_nil := natAdd_ne_natAdd (by decide)
  hi_ne_one := natAdd_ne_natAdd (by decide)

def windowMoveScript (forward : Bool) (rCur rLo rHi : Fin SearchRegs) :
    DCH.Merger.Physical.BridgeCode.Script SearchRegs 10 :=
  if forward then
    .seq (.atom (.read rCur 5 srCurIdx))
      (.seq (.atom (.assignment (.arithmetic .add srCurIdx srOne rLo)))
        (.seq (.atom (.read rCur 7 srJmp))
          (.branch (.equal srJmp srNil)
            (.atom (.read rCur 4 rCur))
            (.seq (.atom (.read srJmp 5 srJmpIdx))
              (.branch (.less srCurIdx srJmpIdx)
                (.branch (.less srJmpIdx rHi)
                  (.atom (.assignment (.copy srJmp rCur)))
                  (.atom (.read rCur 4 rCur)))
                (.atom (.read rCur 4 rCur)))))))
  else
    .seq (.atom (.read rCur 5 srCurIdx))
      (.seq (.atom (.assignment (.copy srCurIdx rHi)))
        (.seq (.atom (.read rCur 6 srJmp))
          (.branch (.equal srJmp srNil)
            (.atom (.read rCur 3 rCur))
            (.seq (.atom (.read srJmp 5 srJmpIdx))
              (.branch (.less srJmpIdx rLo)
                (.atom (.read rCur 3 rCur))
                (.branch (.less srJmpIdx srCurIdx)
                  (.atom (.assignment (.copy srJmp rCur)))
                  (.atom (.read rCur 3 rCur))))))))

def windowMoveRoutine (forward : Bool) (rCur rLo rHi : Fin SearchRegs) :
    Routine SearchRegs 10 :=
  (windowMoveScript forward rCur rLo rHi).code srTmp

def windowMoveClock : ℕ := 12

private theorem windowMoveScript_cost (forward : Bool) (rCur rLo rHi : Fin SearchRegs) :
    (windowMoveScript forward rCur rLo rHi).cost = windowMoveClock := by
  cases forward <;> rfl

private theorem script_seq_exec {R F : ℕ}
    {a b : DCH.Merger.Physical.BridgeCode.Script R F} {s u t : Store R F}
    (ha : a.exec s = some u) (hb : b.exec u = some t) :
    (DCH.Merger.Physical.BridgeCode.Script.seq a b).exec s = some t := by
  simp [DCH.Merger.Physical.BridgeCode.Script.exec, ha, hb]

private theorem script_branch_true {R F : ℕ} {c : Comparison R}
    {a b : DCH.Merger.Physical.BridgeCode.Script R F} {s t : Store R F}
    (hc : c.target s = some true) (ha : a.exec s = some t) :
    (DCH.Merger.Physical.BridgeCode.Script.branch c a b).exec s = some t := by
  simp [DCH.Merger.Physical.BridgeCode.Script.exec, hc, ha]

private theorem script_branch_false {R F : ℕ} {c : Comparison R}
    {a b : DCH.Merger.Physical.BridgeCode.Script R F} {s t : Store R F}
    (hc : c.target s = some false) (hb : b.exec s = some t) :
    (DCH.Merger.Physical.BridgeCode.Script.branch c a b).exec s = some t := by
  simp [DCH.Merger.Physical.BridgeCode.Script.exec, hc, hb]

private theorem atom_read_exec {R F : ℕ} {b d : Fin R} {f : Fin F}
    {s : Store R F} {addr : ℕ} {row : Fin F → Word}
    (hb : s.reg b = .ptr addr) (hlk : s.heap.lookup addr = some row) :
    (DCH.Merger.Physical.BridgeCode.Script.atom (.read b f d)).exec s =
      some (s.put d (row f)) := by
  simp [DCH.Merger.Physical.BridgeCode.Script.exec,
    DCH.Merger.Physical.BridgeCode.Atom.exec, hb, hlk]

private theorem atom_copy_exec {R F : ℕ} {x d : Fin R} {s : Store R F} :
    (DCH.Merger.Physical.BridgeCode.Script.atom (.assignment (.copy x d))).exec s =
      some (s.put d (s.reg x)) := by
  simp [DCH.Merger.Physical.BridgeCode.Script.exec,
    DCH.Merger.Physical.BridgeCode.Atom.exec, Assignment.eval]

private theorem atom_add_exec {R F : ℕ} {x y d : Fin R} {s : Store R F} {u v : ℝ}
    (hx : s.reg x = .scalar u) (hy : s.reg y = .scalar v) :
    (DCH.Merger.Physical.BridgeCode.Script.atom
        (.assignment (.arithmetic .add x y d))).exec s =
      some (s.put d (.scalar (u + v))) := by
  simp [DCH.Merger.Physical.BridgeCode.Script.exec,
    DCH.Merger.Physical.BridgeCode.Atom.exec, Assignment.eval, Arithmetic.eval, hx, hy]

private theorem windowMove_forward_exec (rCur rLo rHi : Fin SearchRegs)
    (hregs : WindowMoveRegs rCur rLo rHi)
    (s : Store SearchRegs 10) (addr : ℕ → ℕ) (C : SymSearchChain)
    (jump : ℕ → Bool → Option ℕ) (hC : SearchChainStored s.heap addr C jump)
    (w : Window) (hw : w.Inside w.atIndex) (hhi : w.hi ≤ C.length)
    (hstep : w.atIndex + 1 < w.hi)
    (hcur : s.reg rCur = .ptr (addr w.atIndex))
    (hhi_reg : s.reg rHi = .scalar (w.hi : ℝ))
    (hnil : s.reg srNil = .nil) (hone : s.reg srOne = .scalar 1) :
    ∃ t, (windowMoveScript true rCur rLo rHi).exec s = some t ∧
      t.heap = s.heap ∧
      t.reg rCur = .ptr (addr (w.move true (jump w.atIndex true)).atIndex) ∧
      t.reg rLo = .scalar ((w.move true (jump w.atIndex true)).lo : ℝ) ∧
      t.reg rHi = .scalar ((w.move true (jump w.atIndex true)).hi : ℝ) ∧
      (∀ r : Fin SearchRegs, r ≠ rCur → r ≠ rLo → r ≠ rHi →
        r ≠ srCurIdx → r ≠ srJmp → r ≠ srJmpIdx → t.reg r = s.reg r) := by
  have hi_lt : w.atIndex < C.length := hw.2.trans_le hhi
  have hi1_ne : w.atIndex + 1 ≠ C.length := by omega
  obtain ⟨row, hlk, _, _, _, _, hrow4, hrow5, _, hrow7⟩ := hC.nodeRow w.atIndex hi_lt
  have hcurIdx_ne_one : srCurIdx ≠ srOne := natAdd_ne_natAdd (by decide)
  have hcurIdx_ne_jmp : srCurIdx ≠ srJmp := natAdd_ne_natAdd (by decide)
  have hcurIdx_ne_jmpIdx : srCurIdx ≠ srJmpIdx := natAdd_ne_natAdd (by decide)
  have hcurIdx_ne_nil : srCurIdx ≠ srNil := natAdd_ne_natAdd (by decide)
  have hjmp_ne_jmpIdx : srJmp ≠ srJmpIdx := natAdd_ne_natAdd (by decide)
  have hjmp_ne_nil : srJmp ≠ srNil := natAdd_ne_natAdd (by decide)
  let s1 := s.put srCurIdx (row 5)
  have he1 : (DCH.Merger.Physical.BridgeCode.Script.atom (.read rCur 5 srCurIdx)).exec s =
      some s1 := atom_read_exec hcur hlk
  have hs1_curIdx : s1.reg srCurIdx = .scalar (w.atIndex : ℝ) := by
    simp [s1, Store.put, hrow5]
  have hs1_one : s1.reg srOne = .scalar 1 := by
    simp [s1, Store.put, hcurIdx_ne_one.symm, hone]
  let s2 := s1.put rLo (.scalar ((w.atIndex : ℝ) + 1))
  have he2 : (DCH.Merger.Physical.BridgeCode.Script.atom
      (.assignment (.arithmetic .add srCurIdx srOne rLo))).exec s1 = some s2 :=
    atom_add_exec hs1_curIdx hs1_one
  have hs2_cur : s2.reg rCur = .ptr (addr w.atIndex) := by
    simp [s2, s1, Store.put, hregs.cur_ne_lo, hregs.cur_ne_curIdx, hcur]
  let s3 := s2.put srJmp (row 7)
  have he3 : (DCH.Merger.Physical.BridgeCode.Script.atom (.read rCur 7 srJmp)).exec s2 =
      some s3 := atom_read_exec hs2_cur hlk
  have hs3_cur : s3.reg rCur = .ptr (addr w.atIndex) := by
    simp [s3, Store.put, hregs.cur_ne_jmp, hs2_cur]
  have hs3_lo : s3.reg rLo = .scalar ((w.atIndex + 1 : ℕ) : ℝ) := by
    simp [s3, s2, Store.put, hregs.lo_ne_jmp, Nat.cast_add, Nat.cast_one]
  have hs3_hi : s3.reg rHi = .scalar (w.hi : ℝ) := by
    simp [s3, s2, s1, Store.put, hregs.hi_ne_jmp, hregs.lo_ne_hi.symm, hregs.hi_ne_curIdx, hhi_reg]
  have hs3_nil : s3.reg srNil = .nil := by
    simp [s3, s2, s1, Store.put, hjmp_ne_nil.symm, hregs.lo_ne_nil.symm, hcurIdx_ne_nil.symm, hnil]
  have hs3_curIdx : s3.reg srCurIdx = .scalar (w.atIndex : ℝ) := by
    simp [s3, s2, Store.put, hcurIdx_ne_jmp, hregs.lo_ne_curIdx.symm, hs1_curIdx]
  have hs3_pres : ∀ r : Fin SearchRegs, r ≠ rLo → r ≠ srCurIdx → r ≠ srJmp →
      s3.reg r = s.reg r := by
    intro r hrl hrc hrj
    simp [s3, s2, s1, Store.put, hrl, hrc, hrj]
  have hrow4' : row 4 = .ptr (addr (w.atIndex + 1)) := by
    simp [hrow4, hi1_ne]
  cases hj : jump w.atIndex true with
  | none =>
    have hs3_jmp : s3.reg srJmp = .nil := by simp [s3, Store.put, hrow7, hj]
    let t := s3.put rCur (row 4)
    have hbr : (DCH.Merger.Physical.BridgeCode.Script.branch (.equal srJmp srNil)
        (.atom (.read rCur 4 rCur))
        (.seq (.atom (.read srJmp 5 srJmpIdx))
          (.branch (.less srCurIdx srJmpIdx)
            (.branch (.less srJmpIdx rHi)
              (.atom (.assignment (.copy srJmp rCur)))
              (.atom (.read rCur 4 rCur)))
            (.atom (.read rCur 4 rCur))))).exec s3 = some t :=
      script_branch_true (by simp [Comparison.target, hs3_jmp, hs3_nil])
        (atom_read_exec hs3_cur hlk)
    refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · exact script_seq_exec he1 (script_seq_exec he2 (script_seq_exec he3 hbr))
    · simp [t, Store.put, hrow4', Window.move]
    · simp [t, Store.put, hregs.cur_ne_lo.symm, hs3_lo, Window.move]
    · simp [t, Store.put, hregs.cur_ne_hi.symm, hs3_hi, Window.move]
    · intro r hrc hrl _ hri hrj _
      simp [t, Store.put, hrc, hs3_pres r hrl hri hrj]
  | some j =>
    have hj_lt : j < C.length := hC.jump_lt w.atIndex hi_lt true j hj
    obtain ⟨rowJ, hlkJ, _, _, _, _, _, hrowJ5, _, _⟩ := hC.nodeRow j hj_lt
    have hs3_jmp : s3.reg srJmp = .ptr (addr j) := by simp [s3, Store.put, hrow7, hj]
    let s4 := s3.put srJmpIdx (rowJ 5)
    have he4 : (DCH.Merger.Physical.BridgeCode.Script.atom (.read srJmp 5 srJmpIdx)).exec s3 =
        some s4 := atom_read_exec hs3_jmp hlkJ
    have hs4_cur : s4.reg rCur = .ptr (addr w.atIndex) := by
      simp [s4, Store.put, hregs.cur_ne_jmpIdx, hs3_cur]
    have hs4_lo : s4.reg rLo = .scalar ((w.atIndex + 1 : ℕ) : ℝ) := by
      simp [s4, Store.put, hregs.lo_ne_jmpIdx, hs3_lo]
    have hs4_hi : s4.reg rHi = .scalar (w.hi : ℝ) := by
      simp [s4, Store.put, hregs.hi_ne_jmpIdx, hs3_hi]
    have hs4_curIdx : s4.reg srCurIdx = .scalar (w.atIndex : ℝ) := by
      simp [s4, Store.put, hcurIdx_ne_jmpIdx, hs3_curIdx]
    have hs4_jmp : s4.reg srJmp = .ptr (addr j) := by
      simp [s4, Store.put, hjmp_ne_jmpIdx, hs3_jmp]
    have hs4_jmpIdx : s4.reg srJmpIdx = .scalar (j : ℝ) := by
      simp [s4, Store.put, hrowJ5]
    have hs4_pres : ∀ r : Fin SearchRegs, r ≠ rLo → r ≠ srCurIdx → r ≠ srJmp →
        r ≠ srJmpIdx → s4.reg r = s.reg r := by
      intro r hrl hri hrj hrji
      simp [s4, Store.put, hrji, hs3_pres r hrl hri hrj]
    have hneq_nil : (Comparison.equal srJmp srNil).target s3 = some false := by
      simp [Comparison.target, hs3_jmp, hs3_nil]
    by_cases hlt1 : w.atIndex < j
    · have hcmp1 : (Comparison.less srCurIdx srJmpIdx).target s4 = some true := by
        simp [Comparison.target, hs4_curIdx, hs4_jmpIdx, Nat.cast_lt, hlt1]
      by_cases hlt2 : j < w.hi
      · have hcmp2 : (Comparison.less srJmpIdx rHi).target s4 = some true := by
          simp [Comparison.target, hs4_jmpIdx, hs4_hi, Nat.cast_lt, hlt2]
        let t := s4.put rCur (s4.reg srJmp)
        refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · exact script_seq_exec he1 (script_seq_exec he2 (script_seq_exec he3
            (script_branch_false hneq_nil (script_seq_exec he4
              (script_branch_true hcmp1 (script_branch_true hcmp2 atom_copy_exec))))))
        · simp [t, Store.put, hs4_jmp, Window.move, hlt1, hlt2]
        · simp [t, Store.put, hregs.cur_ne_lo.symm, hs4_lo, Window.move]
        · simp [t, Store.put, hregs.cur_ne_hi.symm, hs4_hi, Window.move]
        · intro r hrc hrl _ hri hrj hrji
          simp [t, Store.put, hrc, hs4_pres r hrl hri hrj hrji]
      · have hcmp2 : (Comparison.less srJmpIdx rHi).target s4 = some false := by
          simp [Comparison.target, hs4_jmpIdx, hs4_hi, Nat.cast_lt, hlt2]
        let t := s4.put rCur (row 4)
        refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · exact script_seq_exec he1 (script_seq_exec he2 (script_seq_exec he3
            (script_branch_false hneq_nil (script_seq_exec he4
              (script_branch_true hcmp1 (script_branch_false hcmp2 (atom_read_exec hs4_cur hlk)))))))
        · simp [t, Store.put, hrow4', Window.move, hlt1, hlt2]
        · simp [t, Store.put, hregs.cur_ne_lo.symm, hs4_lo, Window.move]
        · simp [t, Store.put, hregs.cur_ne_hi.symm, hs4_hi, Window.move]
        · intro r hrc hrl _ hri hrj hrji
          simp [t, Store.put, hrc, hs4_pres r hrl hri hrj hrji]
    · have hcmp1 : (Comparison.less srCurIdx srJmpIdx).target s4 = some false := by
        simp [Comparison.target, hs4_curIdx, hs4_jmpIdx, Nat.cast_lt, hlt1]
      let t := s4.put rCur (row 4)
      refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · exact script_seq_exec he1 (script_seq_exec he2 (script_seq_exec he3
          (script_branch_false hneq_nil (script_seq_exec he4
            (script_branch_false hcmp1 (atom_read_exec hs4_cur hlk))))))
      · simp [t, Store.put, hrow4', Window.move, hlt1]
      · simp [t, Store.put, hregs.cur_ne_lo.symm, hs4_lo, Window.move]
      · simp [t, Store.put, hregs.cur_ne_hi.symm, hs4_hi, Window.move]
      · intro r hrc hrl _ hri hrj hrji
        simp [t, Store.put, hrc, hs4_pres r hrl hri hrj hrji]

private theorem windowMove_backward_exec (rCur rLo rHi : Fin SearchRegs)
    (hregs : WindowMoveRegs rCur rLo rHi)
    (s : Store SearchRegs 10) (addr : ℕ → ℕ) (C : SymSearchChain)
    (jump : ℕ → Bool → Option ℕ) (hC : SearchChainStored s.heap addr C jump)
    (w : Window) (hw : w.Inside w.atIndex) (hhi : w.hi ≤ C.length)
    (hstep : w.lo < w.atIndex)
    (hcur : s.reg rCur = .ptr (addr w.atIndex))
    (hlo_reg : s.reg rLo = .scalar (w.lo : ℝ))
    (hnil : s.reg srNil = .nil) :
    ∃ t, (windowMoveScript false rCur rLo rHi).exec s = some t ∧
      t.heap = s.heap ∧
      t.reg rCur = .ptr (addr (w.move false (jump w.atIndex false)).atIndex) ∧
      t.reg rLo = .scalar ((w.move false (jump w.atIndex false)).lo : ℝ) ∧
      t.reg rHi = .scalar ((w.move false (jump w.atIndex false)).hi : ℝ) ∧
      (∀ r : Fin SearchRegs, r ≠ rCur → r ≠ rLo → r ≠ rHi →
        r ≠ srCurIdx → r ≠ srJmp → r ≠ srJmpIdx → t.reg r = s.reg r) := by
  have hi_lt : w.atIndex < C.length := hw.2.trans_le hhi
  have hi0_ne : w.atIndex ≠ 0 := by omega
  obtain ⟨row, hlk, _, _, _, hrow3, _, hrow5, hrow6, _⟩ := hC.nodeRow w.atIndex hi_lt
  have hcurIdx_ne_jmp : srCurIdx ≠ srJmp := natAdd_ne_natAdd (by decide)
  have hcurIdx_ne_jmpIdx : srCurIdx ≠ srJmpIdx := natAdd_ne_natAdd (by decide)
  have hcurIdx_ne_nil : srCurIdx ≠ srNil := natAdd_ne_natAdd (by decide)
  have hjmp_ne_jmpIdx : srJmp ≠ srJmpIdx := natAdd_ne_natAdd (by decide)
  have hjmp_ne_nil : srJmp ≠ srNil := natAdd_ne_natAdd (by decide)
  let s1 := s.put srCurIdx (row 5)
  have he1 : (DCH.Merger.Physical.BridgeCode.Script.atom (.read rCur 5 srCurIdx)).exec s =
      some s1 := atom_read_exec hcur hlk
  have hs1_curIdx : s1.reg srCurIdx = .scalar (w.atIndex : ℝ) := by
    simp [s1, Store.put, hrow5]
  let s2 := s1.put rHi (s1.reg srCurIdx)
  have he2 : (DCH.Merger.Physical.BridgeCode.Script.atom
      (.assignment (.copy srCurIdx rHi))).exec s1 = some s2 := atom_copy_exec
  have hs2_cur : s2.reg rCur = .ptr (addr w.atIndex) := by
    simp [s2, s1, Store.put, hregs.cur_ne_hi, hregs.cur_ne_curIdx, hcur]
  let s3 := s2.put srJmp (row 6)
  have he3 : (DCH.Merger.Physical.BridgeCode.Script.atom (.read rCur 6 srJmp)).exec s2 =
      some s3 := atom_read_exec hs2_cur hlk
  have hs3_cur : s3.reg rCur = .ptr (addr w.atIndex) := by
    simp [s3, Store.put, hregs.cur_ne_jmp, hs2_cur]
  have hs3_lo : s3.reg rLo = .scalar (w.lo : ℝ) := by
    simp [s3, s2, s1, Store.put, hregs.lo_ne_jmp, hregs.lo_ne_hi, hregs.lo_ne_curIdx, hlo_reg]
  have hs3_hi : s3.reg rHi = .scalar (w.atIndex : ℝ) := by
    simp [s3, s2, Store.put, hregs.hi_ne_jmp, hs1_curIdx]
  have hs3_nil : s3.reg srNil = .nil := by
    simp [s3, s2, s1, Store.put, hjmp_ne_nil.symm, hregs.hi_ne_nil.symm, hcurIdx_ne_nil.symm, hnil]
  have hs3_curIdx : s3.reg srCurIdx = .scalar (w.atIndex : ℝ) := by
    simp [s3, s2, Store.put, hcurIdx_ne_jmp, hregs.hi_ne_curIdx.symm, hs1_curIdx]
  have hs3_pres : ∀ r : Fin SearchRegs, r ≠ rHi → r ≠ srCurIdx → r ≠ srJmp →
      s3.reg r = s.reg r := by
    intro r hrh hrc hrj
    simp [s3, s2, s1, Store.put, hrh, hrc, hrj]
  have hrow3' : row 3 = .ptr (addr (w.atIndex - 1)) := by
    simp [hrow3, hi0_ne]
  cases hj : jump w.atIndex false with
  | none =>
    have hs3_jmp : s3.reg srJmp = .nil := by simp [s3, Store.put, hrow6, hj]
    let t := s3.put rCur (row 3)
    have hbr : (DCH.Merger.Physical.BridgeCode.Script.branch (.equal srJmp srNil)
        (.atom (.read rCur 3 rCur))
        (.seq (.atom (.read srJmp 5 srJmpIdx))
          (.branch (.less srJmpIdx rLo)
            (.atom (.read rCur 3 rCur))
            (.branch (.less srJmpIdx srCurIdx)
              (.atom (.assignment (.copy srJmp rCur)))
              (.atom (.read rCur 3 rCur)))))).exec s3 = some t :=
      script_branch_true (by simp [Comparison.target, hs3_jmp, hs3_nil])
        (atom_read_exec hs3_cur hlk)
    refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · exact script_seq_exec he1 (script_seq_exec he2 (script_seq_exec he3 hbr))
    · simp [t, Store.put, hrow3', Window.move]
    · simp [t, Store.put, hregs.cur_ne_lo.symm, hs3_lo, Window.move]
    · simp [t, Store.put, hregs.cur_ne_hi.symm, hs3_hi, Window.move]
    · intro r hrc _ hrh hri hrj _
      simp [t, Store.put, hrc, hs3_pres r hrh hri hrj]
  | some j =>
    have hj_lt : j < C.length := hC.jump_lt w.atIndex hi_lt false j hj
    obtain ⟨rowJ, hlkJ, _, _, _, _, _, hrowJ5, _, _⟩ := hC.nodeRow j hj_lt
    have hs3_jmp : s3.reg srJmp = .ptr (addr j) := by simp [s3, Store.put, hrow6, hj]
    let s4 := s3.put srJmpIdx (rowJ 5)
    have he4 : (DCH.Merger.Physical.BridgeCode.Script.atom (.read srJmp 5 srJmpIdx)).exec s3 =
        some s4 := atom_read_exec hs3_jmp hlkJ
    have hs4_cur : s4.reg rCur = .ptr (addr w.atIndex) := by
      simp [s4, Store.put, hregs.cur_ne_jmpIdx, hs3_cur]
    have hs4_lo : s4.reg rLo = .scalar (w.lo : ℝ) := by
      simp [s4, Store.put, hregs.lo_ne_jmpIdx, hs3_lo]
    have hs4_hi : s4.reg rHi = .scalar (w.atIndex : ℝ) := by
      simp [s4, Store.put, hregs.hi_ne_jmpIdx, hs3_hi]
    have hs4_curIdx : s4.reg srCurIdx = .scalar (w.atIndex : ℝ) := by
      simp [s4, Store.put, hcurIdx_ne_jmpIdx, hs3_curIdx]
    have hs4_jmp : s4.reg srJmp = .ptr (addr j) := by
      simp [s4, Store.put, hjmp_ne_jmpIdx, hs3_jmp]
    have hs4_jmpIdx : s4.reg srJmpIdx = .scalar (j : ℝ) := by
      simp [s4, Store.put, hrowJ5]
    have hs4_pres : ∀ r : Fin SearchRegs, r ≠ rHi → r ≠ srCurIdx → r ≠ srJmp →
        r ≠ srJmpIdx → s4.reg r = s.reg r := by
      intro r hrh hri hrj hrji
      simp [s4, Store.put, hrji, hs3_pres r hrh hri hrj]
    have hneq_nil : (Comparison.equal srJmp srNil).target s3 = some false := by
      simp [Comparison.target, hs3_jmp, hs3_nil]
    by_cases hlt1 : j < w.lo
    · have hcmp1 : (Comparison.less srJmpIdx rLo).target s4 = some true := by
        simp [Comparison.target, hs4_jmpIdx, hs4_lo, Nat.cast_lt, hlt1]
      have hnotle : ¬ (w.lo ≤ j) := by omega
      let t := s4.put rCur (row 3)
      refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · exact script_seq_exec he1 (script_seq_exec he2 (script_seq_exec he3
          (script_branch_false hneq_nil (script_seq_exec he4
            (script_branch_true hcmp1 (atom_read_exec hs4_cur hlk))))))
      · simp [t, Store.put, hrow3', Window.move, hnotle]
      · simp [t, Store.put, hregs.cur_ne_lo.symm, hs4_lo, Window.move]
      · simp [t, Store.put, hregs.cur_ne_hi.symm, hs4_hi, Window.move]
      · intro r hrc _ hrh hri hrj hrji
        simp [t, Store.put, hrc, hs4_pres r hrh hri hrj hrji]
    · have hle : w.lo ≤ j := by omega
      have hcmp1 : (Comparison.less srJmpIdx rLo).target s4 = some false := by
        simp [Comparison.target, hs4_jmpIdx, hs4_lo, Nat.cast_lt, hlt1]
      by_cases hlt2 : j < w.atIndex
      · have hcmp2 : (Comparison.less srJmpIdx srCurIdx).target s4 = some true := by
          simp [Comparison.target, hs4_jmpIdx, hs4_curIdx, Nat.cast_lt, hlt2]
        let t := s4.put rCur (s4.reg srJmp)
        refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · exact script_seq_exec he1 (script_seq_exec he2 (script_seq_exec he3
            (script_branch_false hneq_nil (script_seq_exec he4
              (script_branch_false hcmp1 (script_branch_true hcmp2 atom_copy_exec))))))
        · simp [t, Store.put, hs4_jmp, Window.move, hle, hlt2]
        · simp [t, Store.put, hregs.cur_ne_lo.symm, hs4_lo, Window.move]
        · simp [t, Store.put, hregs.cur_ne_hi.symm, hs4_hi, Window.move]
        · intro r hrc _ hrh hri hrj hrji
          simp [t, Store.put, hrc, hs4_pres r hrh hri hrj hrji]
      · have hcmp2 : (Comparison.less srJmpIdx srCurIdx).target s4 = some false := by
          simp [Comparison.target, hs4_jmpIdx, hs4_curIdx, Nat.cast_lt, hlt2]
        let t := s4.put rCur (row 3)
        refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · exact script_seq_exec he1 (script_seq_exec he2 (script_seq_exec he3
            (script_branch_false hneq_nil (script_seq_exec he4
              (script_branch_false hcmp1 (script_branch_false hcmp2 (atom_read_exec hs4_cur hlk)))))))
        · simp [t, Store.put, hrow3', Window.move, hle, hlt2]
        · simp [t, Store.put, hregs.cur_ne_lo.symm, hs4_lo, Window.move]
        · simp [t, Store.put, hregs.cur_ne_hi.symm, hs4_hi, Window.move]
        · intro r hrc _ hrh hri hrj hrji
          simp [t, Store.put, hrc, hs4_pres r hrh hri hrj hrji]

theorem windowMoveRoutine_runs (forward : Bool) (rCur rLo rHi : Fin SearchRegs)
    (hregs : WindowMoveRegs rCur rLo rHi)
    (s : Store SearchRegs 10) (addr : ℕ → ℕ) (C : SymSearchChain)
    (jump : ℕ → Bool → Option ℕ) (hC : SearchChainStored s.heap addr C jump)
    (w : Window) (hw : w.Inside w.atIndex) (hhi : w.hi ≤ C.length)
    (hstep : if forward then w.atIndex + 1 < w.hi else w.lo < w.atIndex)
    (hcur : s.reg rCur = .ptr (addr w.atIndex))
    (hlo : s.reg rLo = .scalar (w.lo : ℝ))
    (hhi_reg : s.reg rHi = .scalar (w.hi : ℝ))
    (hnil : s.reg srNil = .nil) (hone : s.reg srOne = .scalar 1) :
    ∃ t, (windowMoveRoutine forward rCur rLo rHi).Runs s t windowMoveClock s.size ∧
      t.heap = s.heap ∧
      t.reg rCur = .ptr (addr (w.move forward (jump w.atIndex forward)).atIndex) ∧
      t.reg rLo = .scalar ((w.move forward (jump w.atIndex forward)).lo : ℝ) ∧
      t.reg rHi = .scalar ((w.move forward (jump w.atIndex forward)).hi : ℝ) ∧
      (∀ r : Fin SearchRegs, r ≠ rCur → r ≠ rLo → r ≠ rHi →
        r ≠ srCurIdx → r ≠ srJmp → r ≠ srJmpIdx → t.reg r = s.reg r) := by
  cases forward with
  | true =>
    obtain ⟨t, hexec, hheap, hcur', hlo', hhi', hpres⟩ :=
      windowMove_forward_exec rCur rLo rHi hregs s addr C jump hC w hw hhi hstep
        hcur hhi_reg hnil hone
    have hrun := (DCH.Merger.Physical.BridgeCode.Script.sound
      (windowMoveScript true rCur rLo rHi) srTmp hexec).1
    rw [windowMoveScript_cost] at hrun
    exact ⟨t, hrun, hheap, hcur', hlo', hhi', hpres⟩
  | false =>
    obtain ⟨t, hexec, hheap, hcur', hlo', hhi', hpres⟩ :=
      windowMove_backward_exec rCur rLo rHi hregs s addr C jump hC w hw hhi hstep
        hcur hlo hnil
    have hrun := (DCH.Merger.Physical.BridgeCode.Script.sound
      (windowMoveScript false rCur rLo rHi) srTmp hexec).1
    rw [windowMoveScript_cost] at hrun
    exact ⟨t, hrun, hheap, hcur', hlo', hhi', hpres⟩

def searchInitScript : DCH.Merger.Physical.BridgeCode.Script SearchRegs 10 :=
  .seq (.atom (.assignment (.clear srNil)))
    (.seq (.atom (.assignment (.constant 0 srZero)))
      (.seq (.atom (.assignment (.constant 1 srOne)))
        (.seq (.atom (.assignment (.constant 2 srTwo)))
          (.seq (.atom (.assignment (.constant 3 srThree)))
            (.atom (.assignment (.constant 4 srFour)))))))

def searchInitRoutine : Routine SearchRegs 10 :=
  searchInitScript.code srTmp

private theorem searchInitRoutine_runs (s : Store SearchRegs 10) :
    ∃ t, searchInitRoutine.Runs s t 11 s.size ∧ t.heap = s.heap ∧
      t.reg srNil = .nil ∧ t.reg srZero = .scalar 0 ∧ t.reg srOne = .scalar 1 ∧
      t.reg srTwo = .scalar 2 ∧ t.reg srThree = .scalar 3 ∧ t.reg srFour = .scalar 4 ∧
      (∀ r : Fin SearchRegs, r ≠ srNil → r ≠ srZero → r ≠ srOne →
        r ≠ srTwo → r ≠ srThree → r ≠ srFour → t.reg r = s.reg r) := by
  let s1 := s.put srNil .nil
  let s2 := s1.put srZero (.scalar 0)
  let s3 := s2.put srOne (.scalar 1)
  let s4 := s3.put srTwo (.scalar 2)
  let s5 := s4.put srThree (.scalar 3)
  let s6 := s5.put srFour (.scalar 4)
  have hexec : searchInitScript.exec s = some s6 := by
    simp [searchInitScript, DCH.Merger.Physical.BridgeCode.Script.exec,
      DCH.Merger.Physical.BridgeCode.Atom.exec, Assignment.eval, s1, s2, s3, s4, s5, s6]
  have hrun := (DCH.Merger.Physical.BridgeCode.Script.sound searchInitScript srTmp hexec).1
  have hcost : searchInitScript.cost = 11 := rfl
  rw [hcost] at hrun
  refine ⟨s6, hrun, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s6, s5, s4, s3, s2, s1, Store.put, srNil, srZero, srOne, srTwo, srThree, srFour]
  · simp [s6, s5, s4, s3, s2, Store.put, srZero, srOne, srTwo, srThree, srFour]
  · simp [s6, s5, s4, s3, Store.put, srOne, srTwo, srThree, srFour]
  · simp [s6, s5, s4, Store.put, srTwo, srThree, srFour]
  · simp [s6, s5, Store.put, srThree, srFour]
  · simp [s6, Store.put]
  · intro r hn hz h1 h2 h3 h4
    simp [s6, s5, s4, s3, s2, s1, Store.put, hn, hz, h1, h2, h3, h4]

private theorem directionBank_runs (s : Store SearchRegs 10)
    (addrU addrV addrZ : ℕ) (U V : SymNeighbors) (z : SymSep)
    (hUptr : s.reg srU = .ptr addrU) (hVptr : s.reg srV = .ptr addrV)
    (hZptr : s.reg srZ = .ptr addrZ)
    (hUrow : SearchNeighborsRow s.heap addrU U)
    (hVrow : SearchNeighborsRow s.heap addrV V) (hZrow : SymSepRow s.heap addrZ z) :
    ∃ t, (directionRoutine.bank SearchExtraRegs).Runs s t dirClock s.size ∧
      t.heap = s.heap ∧ t.reg srOut = .scalar (moveCode (directionSym U V z)) ∧
      t.reg srU = .ptr addrU ∧ t.reg srV = .ptr addrV ∧ t.reg srZ = .ptr addrZ ∧
      (∀ k : Fin SearchExtraRegs, t.reg (Fin.natAdd DirRegs k) = s.reg (Fin.natAdd DirRegs k)) := by
  obtain ⟨t0, hrun0, hheap0, hout0, hu0, hv0, hz0⟩ :=
    directionRoutine_runs s.base addrU addrV addrZ U V z hUptr hVptr hZptr hUrow hVrow hZrow
  have hbank := Routine.bank_runs directionRoutine s.extra hrun0
  rw [Store.extend_base] at hbank
  refine ⟨t0.extend s.extra, hbank, hheap0, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Store.extend, srOut] using hout0
  · simpa [Store.extend, srU] using hu0
  · simpa [Store.extend, srV] using hv0
  · simpa [Store.extend, srZ] using hz0
  · intro k
    simp [Store.extend, Store.extra]

def searchDispatchStep : Routine SearchRegs 10 :=
  Routine.branch (.equal srOut srOne)
    (windowMoveRoutine false srU srULo srUHi)
    (Routine.branch (.equal srOut srTwo)
      (windowMoveRoutine true srU srULo srUHi)
      (Routine.branch (.equal srOut srThree)
        (windowMoveRoutine false srV srVLo srVHi)
        (windowMoveRoutine true srV srVLo srVHi)))

def searchLoopBody : Routine SearchRegs 10 :=
  Routine.seq srTmp searchDispatchStep (directionRoutine.bank SearchExtraRegs)

def searchWhileLoop : Routine SearchRegs 10 :=
  Routine.repeatWhile (.less srZero srOut) srTmp searchLoopBody

def bridgeSearchRoutine : Routine SearchRegs 10 :=
  Routine.seq srTmp searchInitRoutine
    (Routine.seq srTmp (directionRoutine.bank SearchExtraRegs) searchWhileLoop)

def searchStepClock : ℕ := windowMoveClock + dirClock + 6

def searchInitClock : ℕ := 16

private structure SearchLoopReady (s : Store SearchRegs 10)
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ)
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (st : SearchPosition) : Prop where
  uptr : s.reg srU = .ptr (addrA st.left.atIndex)
  vptr : s.reg srV = .ptr (addrB st.right.atIndex)
  zptr : s.reg srZ = .ptr addrZ
  ulo : s.reg srULo = .scalar (st.left.lo : ℝ)
  uhi : s.reg srUHi = .scalar (st.left.hi : ℝ)
  vlo : s.reg srVLo = .scalar (st.right.lo : ℝ)
  vhi : s.reg srVHi = .scalar (st.right.hi : ℝ)
  nil : s.reg srNil = .nil
  zero : s.reg srZero = .scalar 0
  one : s.reg srOne = .scalar 1
  two : s.reg srTwo = .scalar 2
  three : s.reg srThree = .scalar 3
  four : s.reg srFour = .scalar 4
  out : s.reg srOut =
    .scalar (moveCode (directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z))
  hA : SearchChainStored s.heap addrA A (jump false)
  hB : SearchChainStored s.heap addrB B (jump true)
  hZ : SymSepRow s.heap addrZ z

private theorem srBranch_true {c : Comparison SearchRegs} {P Q : Routine SearchRegs 10}
    {s t : Store SearchRegs 10} {k : ℕ}
    (ht : c.target s = some true) (hr : P.Runs s t k s.size) :
    (Routine.branch c P Q).Runs s t (k + 1) s.size := by
  simpa only [max_self] using Routine.branch_runs (P := P) (Q := Q) ht hr

private theorem srBranch_false {c : Comparison SearchRegs} {P Q : Routine SearchRegs 10}
    {s t : Store SearchRegs 10} {k : ℕ}
    (ht : c.target s = some false) (hr : Q.Runs s t k s.size) :
    (Routine.branch c P Q).Runs s t (k + 1) s.size := by
  simpa only [max_self] using Routine.branch_runs (P := P) (Q := Q) ht hr

private theorem searchDispatchStep_runs (s : Store SearchRegs 10)
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ)
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    {gi gj : ℕ} (htarget : SymBridgeTarget A B z gi gj)
    {st : SearchPosition} (hval : st.Valid A.length B.length gi gj)
    (hready : SearchLoopReady s addrA addrB addrZ A B z jump st)
    {side forward : Bool}
    (hstep : (directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z).step =
      some (side, forward)) :
    let st' := st.move side forward jump
    ∃ s1, searchDispatchStep.Runs s s1 (windowMoveClock + 3) s.size ∧
      s1.heap = s.heap ∧
      s1.reg srU = .ptr (addrA st'.left.atIndex) ∧
      s1.reg srV = .ptr (addrB st'.right.atIndex) ∧
      s1.reg srZ = .ptr addrZ ∧
      s1.reg srULo = .scalar (st'.left.lo : ℝ) ∧
      s1.reg srUHi = .scalar (st'.left.hi : ℝ) ∧
      s1.reg srVLo = .scalar (st'.right.lo : ℝ) ∧
      s1.reg srVHi = .scalar (st'.right.hi : ℝ) ∧
      s1.reg srNil = .nil ∧ s1.reg srZero = .scalar 0 ∧ s1.reg srOne = .scalar 1 ∧
      s1.reg srTwo = .scalar 2 ∧ s1.reg srThree = .scalar 3 ∧ s1.reg srFour = .scalar 4 := by
  have hi : st.left.atIndex < A.length := hval.1.2.trans_le hval.2.2.1
  have hj : st.right.atIndex < B.length := hval.2.2.2.1.2.trans_le hval.2.2.2.2.2
  have hdir := htarget st.left.atIndex hi st.right.atIndex hj side forward hstep
  have hUV_ne : srU ≠ srV := castAdd_ne_castAdd (by decide)
  have hUZ_ne : srU ≠ srZ := castAdd_ne_castAdd (by decide)
  have hVZ_ne : srV ≠ srZ := castAdd_ne_castAdd (by decide)
  cases hm : directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z with
  | found =>
    rw [hm] at hstep
    simp [BridgeMove.step] at hstep
  | leftPrev =>
    rw [hm] at hstep
    simp only [BridgeMove.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hbd : st.left.lo < st.left.atIndex := lt_of_le_of_lt hval.2.1.1 hdir
    obtain ⟨s1, hr1, hheap1, hcur1, hlo1, hhi1, hpres1⟩ :=
      windowMoveRoutine_runs false srU srULo srUHi windowMoveRegs_left s addrA A (jump false)
        hready.hA st.left hval.1 hval.2.2.1 hbd hready.uptr hready.ulo hready.uhi
        hready.nil hready.one
    have hbr : searchDispatchStep.Runs s s1 (windowMoveClock + 1) s.size := by
      have htest : (Comparison.equal srOut srOne).target s = some true := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.one]
      exact srBranch_true htest hr1
    refine ⟨s1, hbr.mono (by omega) le_rfl, hheap1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [SearchPosition.move] using hcur1
    · rw [hpres1 srV hUV_ne.symm (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
        (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hready.vptr]
      simp [SearchPosition.move]
    · rw [hpres1 srZ hUZ_ne.symm (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
        (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hready.zptr]
    · simpa [SearchPosition.move] using hlo1
    · simpa [SearchPosition.move] using hhi1
    · rw [hpres1 srVLo (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.vlo]
      simp [SearchPosition.move]
    · rw [hpres1 srVHi (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.vhi]
      simp [SearchPosition.move]
    · rw [hpres1 srNil (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.nil]
    · rw [hpres1 srZero (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.zero]
    · rw [hpres1 srOne (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.one]
    · rw [hpres1 srTwo (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.two]
    · rw [hpres1 srThree (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.three]
    · rw [hpres1 srFour (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.four]
  | leftNext =>
    rw [hm] at hstep
    simp only [BridgeMove.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hbd : st.left.atIndex + 1 < st.left.hi := by
      have hgi_hi := hval.2.1.2
      simp only [Bool.false_eq_true, ite_false, ite_true] at hdir
      omega
    obtain ⟨s1, hr1, hheap1, hcur1, hlo1, hhi1, hpres1⟩ :=
      windowMoveRoutine_runs true srU srULo srUHi windowMoveRegs_left s addrA A (jump false)
        hready.hA st.left hval.1 hval.2.2.1 hbd hready.uptr hready.ulo hready.uhi
        hready.nil hready.one
    have hbr : searchDispatchStep.Runs s s1 (windowMoveClock + 2) s.size := by
      have htest1 : (Comparison.equal srOut srOne).target s = some false := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.one]
      have htest2 : (Comparison.equal srOut srTwo).target s = some true := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.two]
      exact (srBranch_false htest1 (srBranch_true htest2 hr1)).mono (by omega) le_rfl
    refine ⟨s1, hbr.mono (by omega) le_rfl, hheap1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [SearchPosition.move] using hcur1
    · rw [hpres1 srV hUV_ne.symm (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
        (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hready.vptr]
      simp [SearchPosition.move]
    · rw [hpres1 srZ hUZ_ne.symm (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
        (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hready.zptr]
    · simpa [SearchPosition.move] using hlo1
    · simpa [SearchPosition.move] using hhi1
    · rw [hpres1 srVLo (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.vlo]
      simp [SearchPosition.move]
    · rw [hpres1 srVHi (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.vhi]
      simp [SearchPosition.move]
    · rw [hpres1 srNil (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.nil]
    · rw [hpres1 srZero (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.zero]
    · rw [hpres1 srOne (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.one]
    · rw [hpres1 srTwo (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.two]
    · rw [hpres1 srThree (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.three]
    · rw [hpres1 srFour (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.four]
  | rightPrev =>
    rw [hm] at hstep
    simp only [BridgeMove.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hbd : st.right.lo < st.right.atIndex := lt_of_le_of_lt hval.2.2.2.2.1.1 hdir
    obtain ⟨s1, hr1, hheap1, hcur1, hlo1, hhi1, hpres1⟩ :=
      windowMoveRoutine_runs false srV srVLo srVHi windowMoveRegs_right s addrB B (jump true)
        hready.hB st.right hval.2.2.2.1 hval.2.2.2.2.2 hbd hready.vptr hready.vlo hready.vhi
        hready.nil hready.one
    have hbr : searchDispatchStep.Runs s s1 (windowMoveClock + 3) s.size := by
      have htest1 : (Comparison.equal srOut srOne).target s = some false := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.one]
      have htest2 : (Comparison.equal srOut srTwo).target s = some false := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.two]
      have htest3 : (Comparison.equal srOut srThree).target s = some true := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.three]
      exact (srBranch_false htest1 (srBranch_false htest2 (srBranch_true htest3 hr1))).mono
        (by omega) le_rfl
    refine ⟨s1, hbr, hheap1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpres1 srU hUV_ne (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
        (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hready.uptr]
      simp [SearchPosition.move]
    · simpa [SearchPosition.move] using hcur1
    · rw [hpres1 srZ hVZ_ne.symm (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
        (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hready.zptr]
    · rw [hpres1 srULo (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.ulo]
      simp [SearchPosition.move]
    · rw [hpres1 srUHi (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.uhi]
      simp [SearchPosition.move]
    · simpa [SearchPosition.move] using hlo1
    · simpa [SearchPosition.move] using hhi1
    · rw [hpres1 srNil (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.nil]
    · rw [hpres1 srZero (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.zero]
    · rw [hpres1 srOne (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.one]
    · rw [hpres1 srTwo (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.two]
    · rw [hpres1 srThree (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.three]
    · rw [hpres1 srFour (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.four]
  | rightNext =>
    rw [hm] at hstep
    simp only [BridgeMove.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hbd : st.right.atIndex + 1 < st.right.hi := by
      have hgj_hi := hval.2.2.2.2.1.2
      simp only [ite_true] at hdir
      omega
    obtain ⟨s1, hr1, hheap1, hcur1, hlo1, hhi1, hpres1⟩ :=
      windowMoveRoutine_runs true srV srVLo srVHi windowMoveRegs_right s addrB B (jump true)
        hready.hB st.right hval.2.2.2.1 hval.2.2.2.2.2 hbd hready.vptr hready.vlo hready.vhi
        hready.nil hready.one
    have hbr : searchDispatchStep.Runs s s1 (windowMoveClock + 3) s.size := by
      have htest1 : (Comparison.equal srOut srOne).target s = some false := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.one]
      have htest2 : (Comparison.equal srOut srTwo).target s = some false := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.two]
      have htest3 : (Comparison.equal srOut srThree).target s = some false := by
        simp [Comparison.target, hready.out, hm, moveCode, hready.three]
      exact (srBranch_false htest1 (srBranch_false htest2 (srBranch_false htest3 hr1))).mono
        (by omega) le_rfl
    refine ⟨s1, hbr, hheap1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpres1 srU hUV_ne (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
        (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hready.uptr]
      simp [SearchPosition.move]
    · simpa [SearchPosition.move] using hcur1
    · rw [hpres1 srZ hVZ_ne.symm (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
        (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hready.zptr]
    · rw [hpres1 srULo (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.ulo]
      simp [SearchPosition.move]
    · rw [hpres1 srUHi (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.uhi]
      simp [SearchPosition.move]
    · simpa [SearchPosition.move] using hlo1
    · simpa [SearchPosition.move] using hhi1
    · rw [hpres1 srNil (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.nil]
    · rw [hpres1 srZero (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.zero]
    · rw [hpres1 srOne (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.one]
    · rw [hpres1 srTwo (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.two]
    · rw [hpres1 srThree (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.three]
    · rw [hpres1 srFour (castAdd_ne_natAdd _ _).symm (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
        (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hready.four]

private theorem searchLoopBody_runs (s : Store SearchRegs 10)
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ)
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    {gi gj : ℕ} (htarget : SymBridgeTarget A B z gi gj)
    {st : SearchPosition} (hval : st.Valid A.length B.length gi gj)
    (hready : SearchLoopReady s addrA addrB addrZ A B z jump st)
    {side forward : Bool}
    (hstep : (directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z).step =
      some (side, forward)) :
    let st' := st.move side forward jump
    ∃ s2, searchLoopBody.Runs s s2 (windowMoveClock + dirClock + 4) s.size ∧
      s2.heap = s.heap ∧
      SearchLoopReady s2 addrA addrB addrZ A B z jump st' := by
  have hi : st.left.atIndex < A.length := hval.1.2.trans_le hval.2.2.1
  have hj : st.right.atIndex < B.length := hval.2.2.2.1.2.trans_le hval.2.2.2.2.2
  have hdir := htarget st.left.atIndex hi st.right.atIndex hj side forward hstep
  have hval' := (st.move_spec hval side forward jump hdir).1
  let st' := st.move side forward jump
  have hi' : st'.left.atIndex < A.length := hval'.1.2.trans_le hval'.2.2.1
  have hj' : st'.right.atIndex < B.length := hval'.2.2.2.1.2.trans_le hval'.2.2.2.2.2
  obtain ⟨s1, hr1, hh1, hu1, hv1, hz1, hulo1, huhi1, hvlo1, hvhi1,
      hnil1, hzero1, hone1, htwo1, hthree1, hfour1⟩ :=
    searchDispatchStep_runs s addrA addrB addrZ A B z jump htarget hval hready hstep
  have hA1 : SearchChainStored s1.heap addrA A (jump false) := by simpa only [hh1] using hready.hA
  have hB1 : SearchChainStored s1.heap addrB B (jump true) := by simpa only [hh1] using hready.hB
  have hZ1 : SymSepRow s1.heap addrZ z := by simpa only [hh1] using hready.hZ
  obtain ⟨s2, hr2, hh2, hout2, hu2, hv2, hz2, hextra2⟩ :=
    directionBank_runs s1 (addrA st'.left.atIndex) (addrB st'.right.atIndex) addrZ
      (A.node st'.left.atIndex) (B.node st'.right.atIndex) z hu1 hv1 hz1
      (hA1.neighborsRow hi') (hB1.neighborsRow hj') hZ1
  have hseq := Routine.seq_runs srTmp hr1 hr2
  have hs1sz : s1.size = s.size := congrArg (fun heap => heap.keys.card) hh1
  rw [hs1sz, max_self] at hseq
  refine ⟨s2, ?_, hh2.trans hh1, ?_⟩
  · exact hseq.mono (by omega) le_rfl
  · refine ⟨hu2, hv2, hz2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout2, ?_, ?_, ?_⟩
    · exact (hextra2 ⟨0, by decide⟩).trans hulo1
    · exact (hextra2 ⟨1, by decide⟩).trans huhi1
    · exact (hextra2 ⟨2, by decide⟩).trans hvlo1
    · exact (hextra2 ⟨3, by decide⟩).trans hvhi1
    · exact (hextra2 ⟨4, by decide⟩).trans hnil1
    · exact (hextra2 ⟨5, by decide⟩).trans hzero1
    · exact (hextra2 ⟨6, by decide⟩).trans hone1
    · exact (hextra2 ⟨7, by decide⟩).trans htwo1
    · exact (hextra2 ⟨8, by decide⟩).trans hthree1
    · exact (hextra2 ⟨9, by decide⟩).trans hfour1
    · simpa only [hh2] using hA1
    · simpa only [hh2] using hB1
    · simpa only [hh2] using hZ1

private theorem searchWhileLoop_runs (addrA addrB : ℕ → ℕ) (addrZ : ℕ)
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    {gi gj : ℕ} (htarget : SymBridgeTarget A B z gi gj)
    (fuel : ℕ) :
    ∀ (st : SearchPosition) (s : Store SearchRegs 10) (r : SearchResult),
      st.Valid A.length B.length gi gj →
      SearchLoopReady s addrA addrB addrZ A B z jump st →
      symBridgeLoop A B z jump fuel st = some r →
      ∃ t, searchWhileLoop.Runs s t (searchStepClock * (r.tests - 1) + 1) s.size ∧
        t.heap = s.heap ∧
        SearchLoopReady t addrA addrB addrZ A B z jump r.final ∧
        t.reg srOut = .scalar 0 := by
  induction fuel with
  | zero =>
    intro st s r _ _ hloop
    simp [symBridgeLoop] at hloop
  | succ fuel ih =>
    intro st s r hval hready hloop
    unfold symBridgeLoop at hloop
    cases hm : (directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z).step with
    | none =>
      rw [hm] at hloop
      obtain rfl := Option.some.inj hloop
      have hfound : directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z = .found := by
        cases hdir : directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z <;>
          simp_all [BridgeMove.step]
      have hout0 : s.reg srOut = .scalar 0 := by
        simpa [hfound, moveCode] using hready.out
      have hdone : (Comparison.less srZero srOut).target s = some false := by
        simp [Comparison.target, hready.zero, hout0]
      exact ⟨s, Routine.while_done hdone, rfl, hready, hout0⟩
    | some pair =>
      obtain ⟨side, forward⟩ := pair
      rw [hm] at hloop
      cases hrec : symBridgeLoop A B z jump fuel (st.move side forward jump) with
      | none => simp [hrec] at hloop
      | some r' =>
        simp [hrec] at hloop
        obtain rfl := hloop
        have hpos : 0 < moveCode (directionSym (A.node st.left.atIndex)
            (B.node st.right.atIndex) z) := by
          cases hdir : directionSym (A.node st.left.atIndex) (B.node st.right.atIndex) z <;>
            simp_all [BridgeMove.step, moveCode]
        have hgo : (Comparison.less srZero srOut).target s = some true := by
          simp [Comparison.target, hready.zero, hready.out, hpos]
        have hi : st.left.atIndex < A.length := hval.1.2.trans_le hval.2.2.1
        have hj : st.right.atIndex < B.length := hval.2.2.2.1.2.trans_le hval.2.2.2.2.2
        have hdir := htarget st.left.atIndex hi st.right.atIndex hj side forward hm
        have hval' := (st.move_spec hval side forward jump hdir).1
        obtain ⟨s2, hbody, hh2, hready2⟩ :=
          searchLoopBody_runs s addrA addrB addrZ A B z jump htarget hval hready hm
        obtain ⟨t, hrest, hht, hreadyt, houtt⟩ :=
          ih (st.move side forward jump) s2 r' hval' hready2 hrec
        have hstep_run := Routine.while_step hgo hbody hrest
        have hs2sz : s2.size = s.size := congrArg (fun heap => heap.keys.card) hh2
        have hr'pos : 1 ≤ r'.tests := symBridgeLoop_tests_pos hrec
        have htime : windowMoveClock + dirClock + 4 + 2 +
            (searchStepClock * (r'.tests - 1) + 1) =
            searchStepClock * (r'.tests + 1 - 1) + 1 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr'pos
          rw [hk, Nat.add_sub_cancel, Nat.add_sub_cancel]
          dsimp only [searchStepClock]
          ring
        rw [hs2sz, max_self, max_self, htime] at hstep_run
        exact ⟨t, hstep_run, hht.trans hh2, hreadyt, houtt⟩

theorem bridgeSearchRoutine_runs
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ)
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (s : Store SearchRegs 10)
    (hA : SearchChainStored s.heap addrA A (jump false))
    (hB : SearchChainStored s.heap addrB B (jump true))
    (hZ : SymSepRow s.heap addrZ z)
    {gi gj : ℕ} (htarget : SymBridgeTarget A B z gi gj)
    {fuel : ℕ} {st : SearchPosition} {r : SearchResult}
    (hval : st.Valid A.length B.length gi gj)
    (hloop : symBridgeLoop A B z jump fuel st = some r)
    (hU : s.reg srU = .ptr (addrA st.left.atIndex))
    (hV : s.reg srV = .ptr (addrB st.right.atIndex))
    (hZptr : s.reg srZ = .ptr addrZ)
    (hULo : s.reg srULo = .scalar (st.left.lo : ℝ))
    (hUHi : s.reg srUHi = .scalar (st.left.hi : ℝ))
    (hVLo : s.reg srVLo = .scalar (st.right.lo : ℝ))
    (hVHi : s.reg srVHi = .scalar (st.right.hi : ℝ)) :
    ∃ t, bridgeSearchRoutine.Runs s t (searchStepClock * r.tests + searchInitClock) s.size ∧
      t.heap = s.heap ∧
      t.reg srU = .ptr (addrA r.final.left.atIndex) ∧
      t.reg srV = .ptr (addrB r.final.right.atIndex) ∧
      t.reg srZ = .ptr addrZ ∧
      t.reg srOut = .scalar 0 := by
  have hi : st.left.atIndex < A.length := hval.1.2.trans_le hval.2.2.1
  have hj : st.right.atIndex < B.length := hval.2.2.2.1.2.trans_le hval.2.2.2.2.2
  obtain ⟨s1, hr1, hh1, hnil1, hzero1, hone1, htwo1, hthree1, hfour1, hpres1⟩ :=
    searchInitRoutine_runs s
  have hu1 : s1.reg srU = .ptr (addrA st.left.atIndex) := by
    rw [hpres1 srU (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
      (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hU]
  have hv1 : s1.reg srV = .ptr (addrB st.right.atIndex) := by
    rw [hpres1 srV (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
      (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hV]
  have hz1 : s1.reg srZ = .ptr addrZ := by
    rw [hpres1 srZ (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _)
      (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _) (castAdd_ne_natAdd _ _), hZptr]
  have hulo1 : s1.reg srULo = .scalar (st.left.lo : ℝ) := by
    rw [hpres1 srULo (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
      (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
      (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hULo]
  have huhi1 : s1.reg srUHi = .scalar (st.left.hi : ℝ) := by
    rw [hpres1 srUHi (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
      (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
      (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hUHi]
  have hvlo1 : s1.reg srVLo = .scalar (st.right.lo : ℝ) := by
    rw [hpres1 srVLo (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
      (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
      (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hVLo]
  have hvhi1 : s1.reg srVHi = .scalar (st.right.hi : ℝ) := by
    rw [hpres1 srVHi (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
      (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide))
      (natAdd_ne_natAdd (by decide)) (natAdd_ne_natAdd (by decide)), hVHi]
  have hA1 : SearchChainStored s1.heap addrA A (jump false) := by simpa only [hh1] using hA
  have hB1 : SearchChainStored s1.heap addrB B (jump true) := by simpa only [hh1] using hB
  have hZ1 : SymSepRow s1.heap addrZ z := by simpa only [hh1] using hZ
  obtain ⟨s2, hr2, hh2, hout2, hu2, hv2, hz2, hextra2⟩ :=
    directionBank_runs s1 (addrA st.left.atIndex) (addrB st.right.atIndex) addrZ
      (A.node st.left.atIndex) (B.node st.right.atIndex) z hu1 hv1 hz1
      (hA1.neighborsRow hi) (hB1.neighborsRow hj) hZ1
  have hready2 : SearchLoopReady s2 addrA addrB addrZ A B z jump st := by
    refine ⟨hu2, hv2, hz2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout2, ?_, ?_, ?_⟩
    · exact (hextra2 ⟨0, by decide⟩).trans hulo1
    · exact (hextra2 ⟨1, by decide⟩).trans huhi1
    · exact (hextra2 ⟨2, by decide⟩).trans hvlo1
    · exact (hextra2 ⟨3, by decide⟩).trans hvhi1
    · exact (hextra2 ⟨4, by decide⟩).trans hnil1
    · exact (hextra2 ⟨5, by decide⟩).trans hzero1
    · exact (hextra2 ⟨6, by decide⟩).trans hone1
    · exact (hextra2 ⟨7, by decide⟩).trans htwo1
    · exact (hextra2 ⟨8, by decide⟩).trans hthree1
    · exact (hextra2 ⟨9, by decide⟩).trans hfour1
    · simpa only [hh2] using hA1
    · simpa only [hh2] using hB1
    · simpa only [hh2] using hZ1
  obtain ⟨t, hr3, hht, hreadyt, houtt⟩ :=
    searchWhileLoop_runs addrA addrB addrZ A B z jump htarget fuel st s2 r hval hready2 hloop
  have hs1sz : s1.size = s.size := congrArg (fun heap => heap.keys.card) hh1
  have hs2sz : s2.size = s.size := congrArg (fun heap => heap.keys.card) (hh2.trans hh1)
  have hseq := Routine.seq_runs srTmp hr1 (Routine.seq_runs srTmp hr2 hr3)
  rw [hs1sz, hs2sz, max_self, max_self] at hseq
  have hrpos : 1 ≤ r.tests := symBridgeLoop_tests_pos hloop
  have htime : 11 + 1 + (dirClock + 1 + (searchStepClock * (r.tests - 1) + 1)) ≤
      searchStepClock * r.tests + searchInitClock := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hrpos
    rw [hk, Nat.add_sub_cancel]
    dsimp only [searchStepClock, searchInitClock, windowMoveClock]
    have hmul : (12 + dirClock + 6) * (k + 1) = (12 + dirClock + 6) * k + (12 + dirClock + 6) :=
      Nat.mul_succ _ _
    omega
  refine ⟨t, hseq.mono htime le_rfl, hht.trans (hh2.trans hh1),
    hreadyt.uptr, hreadyt.vptr, hreadyt.zptr, houtt⟩

/-! ### End-to-End Soundness via `DCH.Merger.bridgeLoop_correct` -/

theorem bridgeSearchRoutine_sound_at {t : Params} {U V : Finset Point}
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (A_eval : SearchChain U) (B_eval : SearchChain V)
    (hA_match : A.MatchesAt t A_eval) (hB_match : B.MatchesAt t B_eval)
    (left : ∀ x ∈ U, x.1 < z.evalX t) (right : ∀ x ∈ V, z.evalX t < x.1)
    (hdir : ∀ i < A.length, ∀ j < B.length,
      directionSym (A.node i) (B.node j) z =
        DCH.Merger.direction ((A.node i).eval t) ((B.node j).eval t) (z.evalX t))
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ) (s : Store SearchRegs 10)
    (hA : SearchChainStored s.heap addrA A (jump false))
    (hB : SearchChainStored s.heap addrB B (jump true))
    (hZ : SymSepRow s.heap addrZ z)
    {gi gj : ℕ} {s_t : ℝ}
    (hgoal : BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t)
    (fuel : ℕ) (st : SearchPosition)
    (hval : st.Valid A.length B.length gi gj) (hbudget : st.size < fuel)
    (hU : s.reg srU = .ptr (addrA st.left.atIndex))
    (hV : s.reg srV = .ptr (addrB st.right.atIndex))
    (hZptr : s.reg srZ = .ptr addrZ)
    (hULo : s.reg srULo = .scalar (st.left.lo : ℝ))
    (hUHi : s.reg srUHi = .scalar (st.left.hi : ℝ))
    (hVLo : s.reg srVLo = .scalar (st.right.lo : ℝ))
    (hVHi : s.reg srVHi = .scalar (st.right.hi : ℝ)) :
    ∃ (r : SearchResult) (t_store : Store SearchRegs 10),
      symBridgeLoop A B z jump fuel st = some r ∧
      r.Valid A_eval B_eval st ∧
      BridgeContacts U V
        ((A.node r.final.left.atIndex).point.eval t)
        ((B.node r.final.right.atIndex).point.eval t)
        (edgeSlope ((A.node r.final.left.atIndex).point.eval t)
          ((B.node r.final.right.atIndex).point.eval t)) ∧
      bridgeSearchRoutine.Runs s t_store (searchStepClock * r.tests + searchInitClock) s.size ∧
      t_store.heap = s.heap ∧
      t_store.reg srU = .ptr (addrA r.final.left.atIndex) ∧
      t_store.reg srV = .ptr (addrB r.final.right.atIndex) ∧
      t_store.reg srZ = .ptr addrZ ∧
      t_store.reg srOut = .scalar 0 := by
  have hgi : gi < A.length := hval.2.1.2.trans_le hval.2.2.1
  have hgj : gj < B.length := hval.2.2.2.2.1.2.trans_le hval.2.2.2.2.2
  have htarget : SymBridgeTarget A B z gi gj :=
    symBridgeTarget_of_eval hA_match hB_match left right hgi hgj hgoal hdir
  have hvalE : st.Valid A_eval.length B_eval.length gi gj := by
    simpa only [hA_match.length_eq, hB_match.length_eq] using hval
  obtain ⟨r, hbloop, hrvalid⟩ :=
    DCH.Merger.bridgeLoop_correct A_eval B_eval left right jump hgoal fuel st hvalE hbudget
  have hsymloop : symBridgeLoop A B z jump fuel st = some r :=
    (symBridgeLoop_eq_bridgeLoop_at A_eval B_eval hA_match hB_match left right jump hgoal hdir
      fuel st hval).trans hbloop
  have hfinal := symBridgeLoop_final_valid htarget hval hsymloop
  have hfi : r.final.left.atIndex < A.length := hfinal.1.2.trans_le hfinal.2.2.1
  have hfj : r.final.right.atIndex < B.length := hfinal.2.2.2.1.2.trans_le hfinal.2.2.2.2.2
  have hcontact : BridgeContacts U V
      ((A.node r.final.left.atIndex).point.eval t)
      ((B.node r.final.right.atIndex).point.eval t)
      (edgeSlope ((A.node r.final.left.atIndex).point.eval t)
        ((B.node r.final.right.atIndex).point.eval t)) := by
    have hc := hrvalid.contact
    rw [hA_match.node_eq _ hfi, hB_match.node_eq _ hfj] at hc
    exact hc
  obtain ⟨t_store, hrun, hheap, hu, hv, hz, hout⟩ :=
    bridgeSearchRoutine_runs addrA addrB addrZ A B z jump s hA hB hZ htarget hval hsymloop
      hU hV hZptr hULo hUHi hVLo hVHi
  exact ⟨r, t_store, hsymloop, hrvalid, hcontact, hrun, hheap, hu, hv, hz, hout⟩

theorem bridgeSearchRoutine_sound
    (U_pool : Finset Point) (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (hApool : A.pointsIn U_pool) (hBpool : B.pointsIn U_pool)
    (hzpool : ∀ p ∈ z.points, p ∈ activePool U_pool)
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ) (s : Store SearchRegs 10)
    (hA : SearchChainStored s.heap addrA A (jump false))
    (hB : SearchChainStored s.heap addrB B (jump true))
    (hZ : SymSepRow s.heap addrZ z)
    (fuel : ℕ) (st : SearchPosition) (hbudget : st.size < fuel)
    (hU : s.reg srU = .ptr (addrA st.left.atIndex))
    (hV : s.reg srV = .ptr (addrB st.right.atIndex))
    (hZptr : s.reg srZ = .ptr addrZ)
    (hULo : s.reg srULo = .scalar (st.left.lo : ℝ))
    (hUHi : s.reg srUHi = .scalar (st.left.hi : ℝ))
    (hVLo : s.reg srVLo = .scalar (st.right.lo : ℝ))
    (hVHi : s.reg srVHi = .scalar (st.right.hi : ℝ)) :
    ∀ᶠ t in PerturbCmp.levels,
      ∀ {U V : Finset Point} (A_eval : SearchChain U) (B_eval : SearchChain V),
        A.MatchesAt t A_eval → B.MatchesAt t B_eval →
        (∀ x ∈ U, x.1 < z.evalX t) → (∀ x ∈ V, z.evalX t < x.1) →
        z.denomNeZero t →
        ∀ {gi gj : ℕ} {s_t : ℝ},
          BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t →
          st.Valid A.length B.length gi gj →
          ∃ (r : SearchResult) (t_store : Store SearchRegs 10),
            symBridgeLoop A B z jump fuel st = some r ∧
            r.Valid A_eval B_eval st ∧
            BridgeContacts U V
              ((A.node r.final.left.atIndex).point.eval t)
              ((B.node r.final.right.atIndex).point.eval t)
              (edgeSlope ((A.node r.final.left.atIndex).point.eval t)
                ((B.node r.final.right.atIndex).point.eval t)) ∧
            bridgeSearchRoutine.Runs s t_store
              (searchStepClock * r.tests + searchInitClock) s.size ∧
            t_store.heap = s.heap ∧
            t_store.reg srU = .ptr (addrA r.final.left.atIndex) ∧
            t_store.reg srV = .ptr (addrB r.final.right.atIndex) ∧
            t_store.reg srZ = .ptr addrZ ∧
            t_store.reg srOut = .scalar 0 := by
  filter_upwards [directionSym_chain_agrees U_pool A B z hApool hBpool hzpool] with t hdir
  intro U V A_eval B_eval hA_match hB_match left right hzden gi gj s_t hgoal hval
  exact bridgeSearchRoutine_sound_at A B z jump A_eval B_eval hA_match hB_match left right
    (hdir A_eval B_eval hA_match hB_match left right hzden)
    addrA addrB addrZ s hA hB hZ hgoal fuel st hval hbudget hU hV hZptr hULo hUHi hVLo hVHi

theorem bridgeSearchRoutine_sound_uniform
    (U_pool : Finset Point) (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (hApool : A.pointsIn U_pool) (hBpool : B.pointsIn U_pool)
    (hzpool : ∀ p ∈ z.points, p ∈ activePool U_pool)
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ) (s : Store SearchRegs 10)
    (hA : SearchChainStored s.heap addrA A (jump false))
    (hB : SearchChainStored s.heap addrB B (jump true))
    (hZ : SymSepRow s.heap addrZ z)
    (fuel : ℕ) (st : SearchPosition) (hbudget : st.size < fuel)
    (hU : s.reg srU = .ptr (addrA st.left.atIndex))
    (hV : s.reg srV = .ptr (addrB st.right.atIndex))
    (hZptr : s.reg srZ = .ptr addrZ)
    (hULo : s.reg srULo = .scalar (st.left.lo : ℝ))
    (hUHi : s.reg srUHi = .scalar (st.left.hi : ℝ))
    (hVLo : s.reg srVLo = .scalar (st.right.lo : ℝ))
    (hVHi : s.reg srVHi = .scalar (st.right.hi : ℝ))
    (hvalid_ev : ∀ᶠ t in PerturbCmp.levels,
      ∃ (U V : Finset Point) (A_eval : SearchChain U) (B_eval : SearchChain V),
        A.MatchesAt t A_eval ∧ B.MatchesAt t B_eval ∧
        (∀ x ∈ U, x.1 < z.evalX t) ∧ (∀ x ∈ V, z.evalX t < x.1) ∧
        z.denomNeZero t ∧
        ∃ (gi gj : ℕ) (s_t : ℝ),
          BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t ∧
          st.Valid A.length B.length gi gj) :
    ∃ (r : SearchResult) (t_store : Store SearchRegs 10),
      symBridgeLoop A B z jump fuel st = some r ∧
      bridgeSearchRoutine.Runs s t_store (searchStepClock * r.tests + searchInitClock) s.size ∧
      t_store.heap = s.heap ∧
      t_store.reg srU = .ptr (addrA r.final.left.atIndex) ∧
      t_store.reg srV = .ptr (addrB r.final.right.atIndex) ∧
      t_store.reg srZ = .ptr addrZ ∧
      t_store.reg srOut = .scalar 0 ∧
      ∀ᶠ t in PerturbCmp.levels,
        ∀ {U V : Finset Point} (A_eval : SearchChain U) (B_eval : SearchChain V),
          A.MatchesAt t A_eval → B.MatchesAt t B_eval →
          (∀ x ∈ U, x.1 < z.evalX t) → (∀ x ∈ V, z.evalX t < x.1) →
          z.denomNeZero t →
          ∀ {gi gj : ℕ} {s_t : ℝ},
            BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t →
            st.Valid A.length B.length gi gj →
            r.Valid A_eval B_eval st ∧
            BridgeContacts U V
              ((A.node r.final.left.atIndex).point.eval t)
              ((B.node r.final.right.atIndex).point.eval t)
              (edgeSlope ((A.node r.final.left.atIndex).point.eval t)
                ((B.node r.final.right.atIndex).point.eval t)) := by
  have hsound := bridgeSearchRoutine_sound U_pool A B z jump hApool hBpool hzpool
    addrA addrB addrZ s hA hB hZ fuel st hbudget hU hV hZptr hULo hUHi hVLo hVHi
  have hcomb : ∀ᶠ t in PerturbCmp.levels,
      ∃ (r : SearchResult) (t_store : Store SearchRegs 10),
        symBridgeLoop A B z jump fuel st = some r ∧
        bridgeSearchRoutine.Runs s t_store (searchStepClock * r.tests + searchInitClock) s.size ∧
        t_store.heap = s.heap ∧
        t_store.reg srU = .ptr (addrA r.final.left.atIndex) ∧
        t_store.reg srV = .ptr (addrB r.final.right.atIndex) ∧
        t_store.reg srZ = .ptr addrZ ∧
        t_store.reg srOut = .scalar 0 := by
    filter_upwards [hsound, hvalid_ev] with t hs hv
    obtain ⟨U, V, A_eval, B_eval, hAm, hBm, hL, hR, hzd, gi, gj, s_t, hgoal, hval⟩ := hv
    obtain ⟨r, t_store, hsym, _, _, hrun, hheap, hu, hv', hz', hout⟩ :=
      hs A_eval B_eval hAm hBm hL hR hzd hgoal hval
    exact ⟨r, t_store, hsym, hrun, hheap, hu, hv', hz', hout⟩
  obtain ⟨_, r, t_store, hsym, hrun, hheap, hu, hv', hz', hout⟩ := hcomb.exists
  refine ⟨r, t_store, hsym, hrun, hheap, hu, hv', hz', hout, ?_⟩
  filter_upwards [hsound] with t hs
  intro U V A_eval B_eval hAm hBm hL hR hzd gi gj s_t hgoal hval
  obtain ⟨r', _, hsym', hrvalid', hcontact', _⟩ :=
    hs A_eval B_eval hAm hBm hL hR hzd hgoal hval
  have heq : r = r' := Option.some.inj (hsym.symm.trans hsym')
  subst heq
  exact ⟨hrvalid', hcontact'⟩

end DCH.Unified.Merger.SymbolicBridgeSearch

end
