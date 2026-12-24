module

public import DCH.Merger.RimCrossed
import Mathlib.Tactic

/-! Obtain the two witnesses from visible points on the chain
whose extremes are hidden. Both intervals are outside all genuine
edits, including deletions of extreme vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

structure Wings (S T : Finset Point) (l r p q : Point) : Prop extends Nested S T l r where
  first : p∈T
  last : q∈T
  leftTop : p∈upperVertices (S∪T : Finset Point)
  rightTop : q∈upperVertices (S∪T : Finset Point)
  order : p.1<q.1

def tip (S : Finset Point) (l : Point) : Point := (l.1,roof (UpperChain S) l.1)

theorem boundary (a : l∈interior (upperClosure S)) (b : l∈upperVertices T) :
    tip S l∈upperClosure S ∧ (∀ y,(l.1,y)∈upperClosure T → y≤(tip S l).2) ∧
    Spans (UpperChain S) l.1 ∧ Spans (UpperChain T) l.1 := by
  obtain ⟨inner,lt⟩ := interior_iff_roof.mp a
  exact ⟨closure_iff_roof.mpr ⟨span inner,le_rfl⟩,fun _ h => (upperVertex_top b h).trans lt.le,
    span inner,(closure_iff_roof.mp b.1).1⟩

theorem visible (a : p∈upperVertices (S∪T : Finset Point)) :
    ∀y,(p.1,y)∈upperClosure S → y≤p.2 := by
  intro y m
  exact upperVertex_top a (upperClosure_mono
    (show (↑S : Set Point) ⊆ ↑(S∪T : Finset Point) from Finset.subset_union_left) m)

theorem Wings.leftWitness (h : Wings S T l r p q) :
    ∃u : Point,u.1≤p.1 ∧ u∈upperHull S ∧ u∈upperHull T := by
  obtain ⟨inside,top,a,b⟩ := boundary h.low h.left
  have common : ∃x∈Icc (tip S l).1 p.1,Spans (UpperChain T) x ∧ Spans (UpperChain S) x :=
    ⟨l.1,⟨le_rfl,h.lower _ h.first⟩,b,a⟩
  obtain ⟨u,range,t,s⟩ := crossing_from_dominance inside (subset_upperClosure _ h.first)
    top (visible h.leftTop) common
  exact ⟨u,range.2,s,t⟩

theorem Wings.rightWitness (h : Wings S T l r p q) :
    ∃u : Point,q.1≤u.1 ∧ u∈upperHull S ∧ u∈upperHull T := by
  obtain ⟨inside,top,a,b⟩ := boundary h.high h.right
  have common : ∃x∈Icc q.1 (tip S r).1,Spans (UpperChain S) x ∧ Spans (UpperChain T) x :=
    ⟨r.1,⟨h.upper _ h.last,le_rfl⟩,a,b⟩
  obtain ⟨u,range,s,t⟩ := crossing_from_dominance (subset_upperClosure _ h.last) inside
    (visible h.rightTop) top common
  exact ⟨u,range.1,s,t⟩

end Rim

end DCH.Merger
