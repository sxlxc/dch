module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDet
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open DCH.Merger PerturbCmp Filter
open scoped Classical
namespace Columns
open Perturb Perturb.Fixed
open scoped Polynomial
set_option maxHeartbeats 1700000

def drift (w : Weights) (a b : Point) := (weight w b - weight w a)/(b.1 - a.1)
def start (w : Weights) (a b : Point) := weight w a - a.1*drift w a b

theorem gradient (w : Weights) (η : ℝ) (a b : Point) (lt : a.1 < b.1) :
    edgeSlope (move w η a) (move w η b) =
      edgeSlope a b + η^2*(a.1 + b.1) + η^3*drift w a b := by
  simp only [move,Perturb.lift,edgeSlope,drift]
  field_simp [(sub_pos.mpr lt).ne']
  ring

theorem intercept (w : Weights) (η : ℝ) (a b : Point) (lt : a.1 < b.1) :
    edgeHeight (move w η a) (move w η b) 0 =
      edgeHeight a b 0 - η^2*(a.1*b.1) + η^3*start w a b := by
  rw [edgeHeight,gradient w η a b lt]
  simp only [move,Perturb.lift,edgeHeight,start]
  ring

theorem vanishes {a b c d p q : Point} {r : ℝ}
    (h : edgeHeight a b r = edgeHeight c d r)
    (k : edgeHeight a b r = edgeHeight p q r) :
    det (edgeSlope a b - edgeSlope c d) (edgeHeight a b 0 - edgeHeight c d 0)
      (edgeSlope a b - edgeSlope p q) (edgeHeight a b 0 - edgeHeight p q 0) = 0 := by
  unfold edgeHeight at *
  unfold det
  linear_combination (edgeSlope a b - edgeSlope c d)*k - (edgeSlope a b - edgeSlope p q)*h

def Escapes (a b c d p q : Point) :=
  let A := edgeSlope a b - edgeSlope c d
  let B := edgeHeight a b 0 - edgeHeight c d 0
  let C := edgeSlope a b - edgeSlope p q
  let D := edgeHeight a b 0 - edgeHeight p q 0
  let U := a.1+b.1 - (c.1+d.1)
  let V := c.1*d.1 - a.1*b.1
  let X := a.1+b.1 - (p.1+q.1)
  let Y := p.1*q.1 - a.1*b.1
  det A B X Y + det U V C D ≠ 0 ∨ det U V X Y ≠ 0

theorem avoid {a b c d p q : Point} (ok : Escapes a b c d p q) (w : Weights) :
    ∀ᶠ η in PositiveLimit, a.1 < b.1 → c.1 < d.1 → p.1 < q.1 → ∀ r : ℝ,
      edgeHeight (move w η a) (move w η b) r = edgeHeight (move w η c) (move w η d) r →
      edgeHeight (move w η a) (move w η b) r ≠ edgeHeight (move w η p) (move w η q) r := by
  unfold Escapes at ok
  dsimp only at ok
  filter_upwards [det_near _ _ _ _ _ _ _ _ (drift w a b - drift w c d)
      (start w a b - start w c d) (drift w a b - drift w p q)
      (start w a b - start w p q) ok] with η sep
  intro ab cd pq r common eq
  have z := vanishes common eq
  rw [intercept w η a b ab,intercept w η c d cd,intercept w η p q pq,
    gradient w η a b ab,gradient w η c d cd,gradient w η p q pq] at z
  apply sep
  unfold det at z ⊢
  linear_combination z

end Columns

end DCH.Unified.Merger.PhysMergerFinal.Finish
