module

public import DCH.Merger.ClassifyEquality
import Mathlib.Tactic

/-! # Searching the bridge of an equality reported by the actual overlay -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

/-- Ordered contacts, outside sources, and the executed search for a
single equality, allowing either input to own the left contact. -/
def EqualitySearch (S T : Finset Point) (q : Point) (jumps : Bypasses) : Prop :=
  ∃ l r a b, BridgeEvent S T l r a b ∧ q.1 ∈ Icc l.1 r.1 ∧
    l ∈ S ∧ r ∈ T ∧ ∃ s, FindsEvent (S ∪ T) a b jumps s ∧ s.finish=(l,r)

private theorem from_transverse {S T : Finset Point} {a b c d e : Point}
    (ab : Adjacent (upperVertices S) a b) (cd : Adjacent (upperVertices T) c d)
    (xa : e.1 ∈ Ioo a.1 b.1) (xb : e.1 ∈ Ioo c.1 d.1)
    (ya : e.2=edgeHeight a b e.1) (yb : e.2=edgeHeight c d e.1)
    (order : edgeSlope a b < edgeSlope c d) (jumps : Bypasses) : EqualitySearch S T e jumps := by
  obtain ⟨l,r,edge,ls,rt,la,dr,_,_⟩ := transverse_sources ab cd xa xb ya yb order
  have span : e.1 ∈ Ioo l.1 r.1 := ⟨la.trans_lt xa.1,xb.2.trans_le dr⟩
  obtain ⟨s,ht,finish,starts,ends⟩ := event_search ab.1 cd.2.1 (xa.1.trans xb.2) edge ls rt la dr jumps
  refine ⟨l,r,a,d,.transverse b c e ab cd xa xb ya yb order span,⟨span.1.le,span.2.le⟩,ls,rt,s,?_,finish⟩
  exact ⟨ht,finish ▸ edge,starts,fun noThree => (ends noThree).trans finish.symm⟩

theorem EqualityGeometry.search {S T : Finset Point} {q : Point} (geo : EqualityGeometry S T q) (jumps : Bypasses) :
    EqualitySearch S T q jumps ∨ EqualitySearch T S q jumps := by
  cases geo with
  | finite a b c d ab cd ax bx ay by' trans =>
    rcases lt_or_gt_of_ne trans with slope | slope
    · exact .inl (from_transverse ab cd ax bx ay by' slope jumps)
    · exact .inr (from_transverse cd ab bx ax by' ay slope jumps)
  | side dir a b tip ab ax _ tv col above extreme =>
    have inside : tip.1 ∈ Ioo a.1 b.1 := col ▸ ax
    have tipT := upperVertices_subset _ tv
    cases dir
    · obtain ⟨⟨l,r⟩,⟨edge,ltip,tipr,ltm,_,rs,_⟩,_⟩ := right_end_crossing_bridge tipT extreme
        ⟨b,upperVertices_subset _ ab.2.1,inside.2⟩ above
      have swapped : Adjacent (upperVertices (T ∪ S : Finset Point)) l r := by rwa [Finset.union_comm]
      have event : BridgeEvent T S l r tip b := .rightRay a ab inside tv above extreme ⟨ltip,tipr⟩
      obtain ⟨av,bv,la,apart,br,_,_⟩ := event.sources swapped ltm rs
      obtain ⟨s,table,finish,init,ends⟩ := event_search av bv apart swapped ltm rs la br jumps
      exact .inr ⟨l,r,tip,b,event,⟨col ▸ ltip,col ▸ tipr.le⟩,ltm,rs,s,
        ⟨table,finish ▸ swapped,init,fun noThree => (ends noThree).trans finish.symm⟩,finish⟩
    · obtain ⟨⟨l,r⟩,⟨edge,ltip,tipr,ls,_,rt,_⟩,_⟩ := left_end_crossing_bridge tipT extreme
        ⟨a,upperVertices_subset _ ab.1,inside.1⟩ above
      have event : BridgeEvent S T l r a tip := .leftRay b ab inside tv above extreme ⟨ltip,tipr⟩
      obtain ⟨av,bv,la,apart,br,_,_⟩ := event.sources edge ls rt
      obtain ⟨s,table,finish,init,ends⟩ := event_search av bv apart edge ls rt la br jumps
      exact .inl ⟨l,r,a,tip,event,⟨col ▸ ltip.le,col ▸ tipr⟩,ls,rt,s,
        ⟨table,finish ▸ edge,init,fun noThree => (ends noThree).trans finish.symm⟩,finish⟩

/-- For disjoint input colors in general position, every point of
every equality piece emitted by the sweep admits the directional
search with its correct full union edge and outside source records. -/
theorem reported_equality_search {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {piece : EqualityPiece} (reported : piece ∈ (equalities (UpperChain S) (UpperChain T)).1)
    {q : Point} (onPiece : piece.On q) (jumps : Bypasses) : EqualitySearch S T q jumps ∨ EqualitySearch T S q jumps := by
  obtain ⟨qs,qt⟩ := (equalities_correct S T q).mp ⟨piece,reported,onPiece⟩
  rcases classify_equality gp dis qs qt with geom | geom
  · exact geom.search jumps
  · exact (geom.search jumps).symm

end DCH.Merger
