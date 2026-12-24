module

public import DCH.Merger.RimWitness
import Mathlib.Tactic

/-! Uniform crossing bounds for both choices of edited input.
The two selected witness columns need only enclose the edit. Creation
itself still uses the outermost columns. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

def Covers (S T : Finset Point) (a b : ℝ) :=
  ∃e f : EdgeEquality S T ∅, e.point.1≤a ∧ b≤f.point.1

theorem Covers.weaken {a b c d : ℝ} (cvr : Covers S T a b) (ll : a≤c) (rr : d≤b) :
    Covers S T c d := by
  obtain ⟨e,f,le,ge⟩ := cvr
  exact ⟨e,f,le.trans ll,rr.trans ge⟩

theorem Wings.cover (h : Wings S T l r p q) (gp : GeneralPosition (S∪T : Finset Point))
    (dis : Disjoint S T) : Crossed S T ∧ Covers S T p.1 q.1 ∧ Covers T S p.1 q.1 := by
  obtain ⟨a,la,as_,at_⟩ := h.leftWitness
  obtain ⟨b,lb,bs_,bt⟩ := h.rightWitness
  have u := h.column gp dis as_ at_
  have v := h.column gp dis bs_ bt
  obtain ⟨e,le⟩ := hit gp dis u
  obtain ⟨f,rf⟩ := hit gp dis v
  obtain ⟨c,cl⟩ := h.dual gp dis e
  obtain ⟨d,dr⟩ := h.dual gp dis f
  have one := le.le.trans la
  have two := lb.trans rf.ge
  exact ⟨h.toNested.crossed gp dis u v ((la.trans_lt h.order).trans_le lb),⟨e,f,one,two⟩,
    c,d,by rw [cl];exact one,by rw [dr];exact two⟩

end Rim

end DCH.Merger
