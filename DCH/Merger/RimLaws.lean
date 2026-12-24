module

public import DCH.Merger.RimFrame
import Mathlib.Tactic

/-! The common thresholds are chosen once. Every subset of the
reference history inherits the same raw lists and the same six visible
outer vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

variable {I J : Inputs} {d : Bool} {L : List Point}

namespace Frame
variable {f : Frame}

theorem Suitable.general (h : f.Suitable R) (sub : S⊆R) (gp : GeneralPosition S) :
    GeneralPosition (f.full S) :=
  h.four.position h.d.fresh (f.outer.mono (f.gate.mono (f.inner.mono sub)))
    (h.three.position h.c.fresh (f.gate.mono (f.inner.mono sub))
      (h.two.position h.b.fresh (f.inner.mono sub) (h.one.position h.a.fresh sub gp)))

theorem Suitable.chain (h : f.Suitable R) (sub : S⊆R) :
    UpperChain (f.full S)=f.visible (UpperChain S) := by
  have m := f.gate.mono (f.inner.mono sub)
  obtain ⟨l,r⟩ := h.d.hidden h.c h.three h.four m
  rw [full,outside,middle,first,Ends.unchanged l r,h.three.chain m (h.c.sub m)]
  unfold visible
  rw [h.two.chain (f.inner.mono sub) (h.b.sub (f.inner.mono sub)),h.one.chain sub (h.a.sub sub)]

theorem Suitable.west (h : f.Suitable R) (sub : S⊆R) :
    UpperChain (f.west S)=f.left (UpperChain S) := by
  have m := (f.inner.mono sub).trans (f.gate.ext _)
  rw [Frame.west,first,h.three.chain m (h.c.sub m),h.one.chain sub (h.a.sub sub)]
  rfl

theorem Suitable.east (h : f.Suitable R) (sub : S⊆R) :
    UpperChain (f.east S)=f.right (UpperChain S) := by
  have u := sub.trans (f.inner.ext _)
  have m := f.gate.mono u
  rw [Frame.east,h.four.chain (m.trans (f.outer.ext _)) (h.d.inner.sub m),
    h.two.chain u (h.b.sub u)]
  rfl

theorem members (I : Inputs) :
    I.left.toFinset⊆I.points ∧ I.right.toFinset⊆I.points :=
  ⟨Finset.subset_union_left,Finset.subset_union_right⟩

theorem Suitable.legal (h : f.Suitable R) (sub : I.points⊆R) (ok : I.Legal) :
    (f.pad I).Legal := by
  obtain ⟨l,r⟩ := f.sides I
  exact ⟨by rw [l,h.west ((members I).1.trans sub),←ok.1];rfl,
    by rw [r,h.east ((members I).2.trans sub),←ok.2];rfl⟩

theorem Suitable.visible (h : f.Suitable R) (sub : I.points⊆R) :
    (f.pad I).visible=f.visible I.visible := by
  rw [Inputs.visible,points,h.chain sub]
  rfl

end Frame

end Rim

end DCH.Merger
