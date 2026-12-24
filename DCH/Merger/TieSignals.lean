module

public import DCH.Merger.TieFixed
public import DCH.Merger.TieHorizon
public import DCH.Perturb.FixedCoordinates
import Mathlib.Tactic

/-! Provide formal variable positions for every parameter of both guard frames and the tie-breaking displacement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


open Perturb.Fixed

abbrev heights := both single single
abbrev roll := both single (both heights (both heights (both heights heights)))
abbrev displacements := both single (both single (both (coordinates 6) single))
abbrev signals := both roll (both displacements roll)

theorem roll_ok : Compiles horizon roll := by
  have hh : Compiles high heights := infinity.pair infinity
  intro V p
  exact infinity.pair (hh.pair (hh.pair (hh.pair hh))) p

theorem dust_ok : Compiles dust displacements :=
  epsilon.pair (epsilon.pair (Compiles.pair (coefficients_compile 6) epsilon))

theorem signals_ok : Compiles (horizon.curry (dust.curry horizon)) signals :=
  roll_ok.pair (dust_ok.pair roll_ok)

variable {α X V : Type} {a : X → α → ℝ} {w : X → Dust}
  {p : (V → ℝ) → X → Point}

structure PairForm (a : X → α → ℝ) (p : (V → ℝ) → X → Point) : Prop where
  x : Form a (fun v x => (p v x).1)
  y : Form a (fun v x => (p v x).2)

theorem adjust (e : Follows a displacements w) (h : PairForm a p) (mode : Level) :
    PairForm a (fun v x => Tie.image (w x) ⟨p v x,mode⟩) := by
  have u : Form a (fun (_ : V → ℝ) x => (w x).1) := (e.trans left).load ()
  have v : Form a (fun (_ : V → ℝ) x => (w x).2.1) := ((e.trans right).trans left).load ()
  have fg := ((e.trans right).trans right)
  have coefficients : Follows a (coordinates 6) (fun x => (w x).2.2.1) := fg.trans left
  have z : Form a (fun (_ : V → ℝ) x => (w x).2.2.2) := (fg.trans right).load ()
  have diff : Form a (fun (_ : V → ℝ) x => if mode.side then (w x).2.1 else 0) := by
    cases mode <;> first | exact v | exact Form.scalar 0
  have x := h.x.add diff
  have y := h.y.add ((u.pow 2).mul ((h.x.pow 2).add (u.mul (Form.scalar mode.score))))
  exact ⟨x,y.add ((z.pow 2).mul ((x.pow 2).add (z.mul (polynomial_weight x coefficients))))⟩

end DCH.Merger.Tie
