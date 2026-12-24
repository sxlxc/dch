module

public import DCH.Merger.TieSignals
import Mathlib.Tactic

/-! Eight constant choices of endpoint per frame. The formula uses one common width, one height and a constant offset. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


open Perturb.Fixed Rim

inductive Layer
  | inner | gate | outer | hidden
  deriving DecidableEq

structure Boundary where
  layer : Layer
  east : Bool
  deriving DecidableEq

def Layer.pick : Layer → Rim.Frame → Rim.Ends
  | .inner => Rim.Frame.inner
  | .gate => Rim.Frame.gate
  | .outer => Rim.Frame.outer
  | .hidden => Rim.Frame.hidden

def Boundary.pick (c : Boundary) (r : Rim.Frame) :=
  if c.east then (c.layer.pick r).right else (c.layer.pick r).left

variable {α X V : Type} {a : X → α → ℝ} {w : X → Horizon} {y : X → Pair}
  {t : (V → ℝ) → X → ℝ}

theorem pointForm (h : Form a t) (u : Follows a heights y) (d : Bool) :
    PairForm a (fun v x => if d then (ends (t v x) (y x)).right else (ends (t v x) (y x)).left) := by
  cases d
  · exact ⟨h.neg,((u.trans left).load ()).neg⟩
  · exact ⟨h,((u.trans right).load ()).neg⟩

theorem boundary (u : Follows a roll w) (c : Boundary) :
    PairForm a (fun (_ : V → ℝ) x => c.pick (guards (w x))) := by
  have width : Form a (fun (_ : V → ℝ) x => (w x).1) := (u.trans left).load ()
  have rest := u.trans right
  have tail := rest.trans right
  have last := tail.trans right
  obtain ⟨layer,east⟩ := c
  cases layer with
  | inner => exact pointForm width (rest.trans left) east
  | gate => exact pointForm (width.add (Form.scalar 1)) (tail.trans left) east
  | outer => exact pointForm (width.add (Form.scalar 3)) (last.trans left) east
  | hidden => exact pointForm (width.add (Form.scalar 2)) (last.trans right) east

end DCH.Merger.Tie
