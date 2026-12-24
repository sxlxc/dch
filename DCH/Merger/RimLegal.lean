module

public import DCH.Merger.RimNeighbors
import Mathlib.Tactic

/-! Transport an arbitrary legal edit to the augmented chains.
There is no restriction on whether the original pivot has neighbors
or whether the replacement is empty. -/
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

theorem Suitable.window (h : f.Suitable R) (sub : I.points⊆R) (m : p∈I.side d) :
    ∃lo hi,f.gate.Window ((f.pad I).side d) p lo hi := by
  cases d
  · exact Ends.neighborhood m (h.b.enclosed ((members I).1.trans sub)) _
  · exact Ends.neighborhood m (h.b.bounds (((members I).2.trans sub).trans (f.inner.ext _))) _

theorem Suitable.commute (h : f.Suitable R) (sub : I.points⊆R) (m : p∈I.side d) (L : List Point) :
    (f.pad I).replace d p L=f.pad (I.replace d p L) := by
  cases d
  · change p∈I.left at m
    have left := sub ((members I).1 (List.mem_toFinset.mpr m))
    have first := (h.a.fresh.absent left).1
    have last := (h.c.fresh.absent (f.gate.ext _ (f.inner.ext _ left))).1
    change Inputs.mk (splice p L (f.outer.wrap (f.inner.wrap I.left))) (f.right I.right)=_
    rw [Ends.commute L last (f.inner.member m),Ends.commute L first m]
    rfl
  · change p∈I.right at m
    have right := f.inner.ext _ (sub ((members I).2 (List.mem_toFinset.mpr m)))
    have first := (h.b.fresh.absent right).1
    have last := (h.d.inner.fresh.absent (f.gate.ext _ right)).1
    change Inputs.mk (f.left I.left) (splice p L (f.hidden.wrap (f.gate.wrap I.right)))=_
    rw [Ends.commute L last (f.gate.member m),Ends.commute L first m]
    rfl

theorem shrink (f : Frame) (before after : Inputs) (d : Bool)
    (h : upperClosure (after.side d).toFinset⊆upperClosure (before.side d).toFinset) :
    upperClosure ((f.pad after).side d).toFinset⊆upperClosure ((f.pad before).side d).toFinset := by
  cases d
  · change upperClosure (f.pad after).left.toFinset⊆upperClosure (f.pad before).left.toFinset
    rw [(f.sides _).1,(f.sides _).1]
    exact f.outer.shrink (f.inner.shrink h)
  · change upperClosure (f.pad after).right.toFinset⊆upperClosure (f.pad before).right.toFinset
    rw [(f.sides _).2,(f.sides _).2]
    exact f.hidden.shrink (f.gate.shrink h)

theorem Suitable.edit (h : f.Suitable R) (sub : I.points⊆R)
    (new_ : (I.replace d p L).points⊆R) (legal : LegalReplace I d p L) :
    LegalReplace (f.pad I) d p L := by
  have step := h.commute sub legal.present L
  refine ⟨?_,?_,step.symm ▸ h.legal new_ legal.result,?_⟩
  · have m := legal.present
    cases d
    · exact f.outer.member (f.inner.member m)
    · exact f.hidden.member (f.gate.member m)
  · rw [h.visible sub]
    exact f.outer.member (f.gate.member (f.inner.member legal.exposed))
  · rw [step]
    exact shrink f _ _ _ legal.shrinking

end Frame

end Rim

end DCH.Merger
