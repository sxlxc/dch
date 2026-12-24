module

public import DCH.Merger.RimSeparation
import Mathlib.Tactic

/-! The hidden pair are the ends of the right input. Both gate
vertices appear on the union hull and its two wings enclose both input
neighborhoods of every genuine pivot. -/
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

theorem Suitable.nested (h : f.Suitable R) (l : S⊆R) (r : T⊆R) :
    Nested (f.west S) (f.east T) f.hidden.left f.hidden.right := by
  have cover := f.gate.mono (r.trans (f.inner.ext _))
  obtain ⟨a,b⟩ := h.d.hidden h.c h.three h.four ((f.inner.mono l).trans (f.gate.ext _))
  refine ⟨?_,?_,?_,?_,a,b⟩
  · rw [←mem_upperChain,h.east r]
    simp [Frame.right,Ends.wrap]
  · rw [←mem_upperChain,h.east r]
    simp [Frame.right,Ends.wrap]
  · intro z m
    rcases Ends.mem.mp m with rfl|rfl|m
    · exact h.d.inner.width.le
    · exact le_rfl
    · exact (h.d.inner.before _ (cover m)).le
  · intro z m
    rcases Ends.mem.mp m with rfl|rfl|m
    · exact le_rfl
    · exact h.d.inner.width.le
    · exact (h.d.inner.after _ (cover m)).le

theorem Suitable.wings (h : f.Suitable R) (sub : I.points⊆R) :
    Wings (f.pad I).left.toFinset (f.pad I).right.toFinset
      f.hidden.left f.hidden.right f.gate.left f.gate.right := by
  have l := (members I).1.trans sub
  have r := (members I).2.trans sub
  obtain ⟨a,b⟩ := f.sides I
  refine ⟨by rw [a,b];exact h.nested l r,?_,?_,?_,?_,h.b.width⟩
  · simp [b,Frame.east]
  · simp [b,Frame.east]
  · change f.gate.left∈upperVertices (f.pad I).points
    rw [←mem_upperChain,points,h.chain sub]
    simp [Frame.visible,Ends.wrap]
  · change f.gate.right∈upperVertices (f.pad I).points
    rw [←mem_upperChain,points,h.chain sub]
    simp [Frame.visible,Ends.wrap]

theorem Suitable.cover (h : f.Suitable R) (sub : I.points⊆R)
    (gp : GeneralPosition I.points) (d : Disjoint I.left.toFinset I.right.toFinset) (g : Bool) :
    let X := ((f.pad I).side (!g)).toFinset
    let Y := ((f.pad I).side g).toFinset
    Crossed X Y ∧ Covers X Y f.gate.left.1 f.gate.right.1 := by
  have gen : GeneralPosition (f.pad I).points := by rw [points];exact h.general sub gp
  have ex : Disjoint (f.pad I).left.toFinset (f.pad I).right.toFinset := by
    rw [(f.sides I).1,(f.sides I).2]
    exact h.disjoint ((members I).1.trans sub) ((members I).2.trans sub) d
  obtain ⟨cross,one,two⟩ := (h.wings sub).cover gen ex
  cases g
  · exact ⟨turn cross,two⟩
  · exact ⟨cross,one⟩

end Frame

end Rim

end DCH.Merger
