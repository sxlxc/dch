module
public import DCH.Unified.Merger.PerturbCmp
import Mathlib.Tactic

/-! Two lines with endpoints from opposite lanes cannot meet in any
stored column. The quadratic coefficient in the vertical lift is the
secant of the square function. Its values on the two lines differ by
a quadratic with leading coefficient ±1 in the horizontal translation.
No current-input assumption on the four endpoints is required. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Columns
open DCH.Merger Perturb Perturb.Fixed PerturbCmp Filter
open scoped Polynomial

private theorem cubic (x y z s : ℝ) (nz : z ≠ 0) :
    ∀ᶠ t in PositiveLimit, x + y*t + z*t^2 + s*t^3 ≠ 0 := by
  let A := Polynomial.C x + Polynomial.C y*Polynomial.X +
    Polynomial.C z*Polynomial.X^2 + Polynomial.C s*Polynomial.X^3
  have : ∃ t, A.eval t ≠ 0 := by
    by_contra! bad
    have h := bad 0
    have i := bad 1
    have j := bad (-1)
    norm_num [A] at h i j
    apply nz
    linarith
  obtain ⟨_,good⟩ := this
  simpa [A] using nonzero_near good

private def secant (x a b : ℝ) := a^2 + (a+b)*(x-a)

private theorem coefficient (a b c d p : ℝ) (side pick : Bool) :
    ∀ᶠ v in PositiveLimit, secant (p + if pick then v else 0)
        (a + if side then v else 0) (b + if side then v else 0) ≠
      secant (p + if pick then v else 0)
        (c + if !side then v else 0) (d + if !side then v else 0) := by
  let A : ℝ := if side then 1 else 0
  let B : ℝ := if !side then 1 else 0
  let P : ℝ := if pick then 1 else 0
  have nz : (A-B)*(2*P-1) ≠ 0 := by
    cases side <;> cases pick <;> norm_num [A,B,P]
  filter_upwards [cubic (secant p a b - secant p c d)
    (P*(a+b-c-d)+A*(2*p-a-b)-B*(2*p-c-d)) _ 0 nz] with v ok
  intro eq
  apply ok
  cases side <;> cases pick <;> simp [A,B,P,secant] at eq ⊢ <;> linarith

private def correction (w : Weights) (x : ℝ) (a b : Point) :=
  weight w a + (weight w b - weight w a)/(b.1-a.1)*(x-a.1)

private theorem move_height (w : Weights) (η x : ℝ) (a b : Point) (lt : a.1 < b.1) :
    edgeHeight (move w η a) (move w η b) x =
      edgeHeight a b x + η^2*secant x a.1 b.1 + η^3*correction w x a b := by
  simp only [move,Perturb.lift,edgeHeight,edgeSlope,correction,secant]
  field_simp [(sub_pos.mpr lt).ne']
  ring

private theorem moved (a b c d p : Point) (w : Weights)
    (sep : secant p.1 a.1 b.1 ≠ secant p.1 c.1 d.1) :
    ∀ᶠ η in PositiveLimit, (move w η a).1 < (move w η b).1 →
      (move w η c).1 < (move w η d).1 →
      edgeHeight (move w η a) (move w η b) (move w η p).1 ≠
        edgeHeight (move w η c) (move w η d) (move w η p).1 := by
  filter_upwards [cubic (edgeHeight a b p.1 - edgeHeight c d p.1) 0 _
    (correction w p.1 a b - correction w p.1 c d) (sub_ne_zero.mpr sep)] with η ok
  intro left right
  rw [show (move w η p).1 = p.1 from rfl,move_height w η p.1 a b left,move_height w η p.1 c d right]
  intro eq
  apply ok
  linarith

def mark (h : Tie.Horizon) (p : TaggedPoint) : Tie.Mark :=
  match p.tag with
  | .left => ⟨p.pt, .high⟩
  | .right => ⟨p.pt, .right⟩
  | .demoted => ⟨p.pt, .low⟩
  | .boundary b => ⟨b.pick (Tie.guards h), boundaryLevel b⟩

def side (p : TaggedPoint) : Bool :=
  match p.tag with
  | .left | .demoted => false
  | .right => true
  | .boundary b => (boundaryLevel b).side

theorem marked (h : Tie.Horizon) (p : TaggedPoint) : (mark h p).side = side p := by
  cases p with
  | mk _ tag => cases tag <;> rfl

theorem evaluate (τ : Params) (p : TaggedPoint) :
    p.eval τ = Tie.image τ.2 (mark τ.1 p) := by
  cases p with
  | mk _ tag => cases tag <;> rfl

theorem separate (a b c d p : TaggedPoint) {e : Bool}
    (ha : side a = e) (hb : side b = e) (hc : side c = !e) (hd : side d = !e) :
    ∀ᶠ τ in levels, (a.eval τ).1 < (b.eval τ).1 → (c.eval τ).1 < (d.eval τ).1 →
      edgeHeight (a.eval τ) (b.eval τ) (p.eval τ).1 ≠
        edgeHeight (c.eval τ) (d.eval τ) (p.eval τ).1 := by
  unfold levels Tie.dust
  apply eventually_curry_iff.mpr
  filter_upwards with h
  apply eventually_curry_iff.mpr
  filter_upwards with u
  apply eventually_curry_iff.mpr
  filter_upwards [coefficient (mark h a).x (mark h b).x (mark h c).x (mark h d).x
    (mark h p).x e (side p)] with v sep
  apply eventually_curry_iff.mpr
  filter_upwards with w
  simp only [evaluate]
  exact moved (Tie.shift u v (mark h a)) (Tie.shift u v (mark h b))
    (Tie.shift u v (mark h c)) (Tie.shift u v (mark h d)) (Tie.shift u v (mark h p)) w
    (by simpa only [Tie.shift,marked,ha,hb,hc,hd] using sep)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Columns
