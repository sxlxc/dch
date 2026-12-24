module

public import DCH.Merger.TieDelivery
public import DCH.Merger.RimLegal
import Mathlib.Tactic

/-! Place an outer frame before resolving ties. Every right column lies strictly between two left endpoints, even when the original inputs have only a single column. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

open Rim
variable {f : Rim.Frame}

theorem guarded (h : f.Suitable R) (sub : I.points⊆R) : Guarded (f.pad I) := by
  intro p _ q m eq
  have col : f.hidden.left.1≤q.1 ∧ q.1≤f.hidden.right.1 :=
    h.d.inner.bounds (show (f.gate.wrap I.right).toFinset⊆f.middle R from by
      rw [Ends.wrapped]
      exact f.gate.mono (((Rim.Frame.members I).2.trans sub).trans (f.inner.ext _))) _ m
  have a : f.outer.left∈(f.pad I).left := by simp [Rim.Frame.pad,Rim.Frame.left,Ends.wrap]
  have b : f.outer.right∈(f.pad I).left := by simp [Rim.Frame.pad,Rim.Frame.left,Ends.wrap]
  rw [←eq]
  exact ⟨⟨_,side_in (I:=f.pad I) (d:=false) a,h.d.low.trans_le col.1⟩,
    _,side_in (I:=f.pad I) (d:=false) b,col.2.trans_lt h.d.high⟩

theorem confined (f : Rim.Frame) (sub : I.points⊆R) : (f.pad I).points⊆f.full R := by
  rw [Rim.Frame.points]
  exact f.hidden.mono (f.outer.mono (f.gate.mono (f.inner.mono sub)))

def Coding.domain (C : Coding R) := (pool R).image C.send

theorem Coding.confined (C : Coding R) (sub : I.points⊆R) (H : Finset Point) :
    (C.paint H I).points⊆C.domain := by
  rw [C.all]
  exact Finset.image_subset_image (within H sub)

end DCH.Merger.Tie
