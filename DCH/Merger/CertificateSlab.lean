module

public import DCH.Merger.Slab
import Mathlib.Tactic

/-! Local clearance for point, tangent, boundary, and trivial streak witnesses. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

/-- The inner edge through the equality supports the inner hull. Its line
has reached the selected marker by the stored facing ray intersection. -/
structure BoundaryGap (S : Finset Point) (B : Set Point) where
  selectedMarker : Point
  equality : Point
  c : Point
  d : Point
  innerEdge : Adjacent (upperVertices S) c d
  equalityOnEdge : equality ∈ segment ℝ c d
  equalityOnOuter : equality ∈ frontier B
  selectedOnOuter : selectedMarker ∈ frontier B
  selectedClear : edgeHeight c d selectedMarker.1 ≤ selectedMarker.2

/-- Separation slabs at a fixed polarity, including the exterior of an inner end column.
`strict` incidences are handled in the polarity test, so coincident stretches
cannot masquerade as an ordinary streak. -/
inductive SlabWitness (S T : Finset Point) (H : Finset Shortcut) : Point → Point → Type
  | point (c : PointCertificate S T H) : SlabWitness S T H c.left c.right
  | tangent (c d : PointCertificate S T H) (g : TangentGap c d) : SlabWitness S T H c.right d.left
  | boundaryRight (g : BoundaryGap S (clippedRegion (upperClosure T) H)) :
      SlabWitness S T H g.selectedMarker g.equality
  | boundaryLeft (g : BoundaryGap S (clippedRegion (upperClosure T) H)) :
      SlabWitness S T H g.equality g.selectedMarker
  | trivial (c d : Point) (e : Adjacent (upperVertices S) c d) (a b : Point)
      (ha : a ∈ segment ℝ c d) (hb : b ∈ segment ℝ c d)
      (fa : a ∈ frontier (clippedRegion (upperClosure T) H))
      (fb : b ∈ frontier (clippedRegion (upperClosure T) H)) : SlabWitness S T H a b

  | pastRight (a b : Point) (fa : a ∈ frontier (clippedRegion (upperClosure T) H))
      (fb : b ∈ frontier (clippedRegion (upperClosure T) H))
      (endColumn : ∀ p ∈ S, p.1 ≤ a.1)
      (top : ∀ p ∈ upperClosure S, p.1 = a.1 → p.2 ≤ a.2) : SlabWitness S T H a b
  | pastLeft (a b : Point) (fa : a ∈ frontier (clippedRegion (upperClosure T) H))
      (fb : b ∈ frontier (clippedRegion (upperClosure T) H))
      (endColumn : ∀ p ∈ S, b.1 ≤ p.1)
      (top : ∀ p ∈ upperClosure S, p.1 = b.1 → p.2 ≤ b.2) : SlabWitness S T H a b

private theorem chord_edge_eq {c d q : Point} (hcd : c.1 < d.1) (hq : q ∈ segment ℝ c d) :
    q.2 = edgeHeight c d q.1 := by
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hq
  change u*c.2+v*d.2 = edgeHeight c d (u*c.1+v*d.1)
  unfold edgeHeight edgeSlope
  field_simp [(sub_pos.mpr hcd).ne']
  linear_combination c.1 * d.2 * -huv + c.2 * d.1 * huv

private theorem chord_of_support {S : Finset Point} {a b c d w : Point}
    (e : Adjacent (upperVertices S) c d) (hw : w ∈ upperClosure S) (hab : a.1 < b.1)
    (ha : edgeHeight c d a.1 ≤ a.2) (hb : edgeHeight c d b.1 ≤ b.2)
    (hx : w.1 ∈ Icc a.1 b.1) : w.2 ≤ edgeHeight a b w.1 := by
  let m := edgeSlope c d
  let k := c.2-m*c.1
  have he (x : ℝ) : edgeHeight c d x = m*x+k := by dsimp [m,k,edgeHeight]; ring
  apply (upperEdge_support e w hw).trans
  rw [he] at ha hb ⊢
  exact edgeHeight_ge_in_slab hab ha hb hx

/-- Paper Lemma 12, the chord inequality common to all positive-width
certificate types. A point certificate also provides a strict inequality via
`pointChord_clear`. -/
theorem chordInCertificateSlab {S T : Finset Point} {H : Finset Shortcut} {a b w : Point}
    (k : SlabWitness S T H a b) (hw : w ∈ upperClosure S) (hab : a.1 < b.1)
    (hx : w.1 ∈ Icc a.1 b.1) : w.2 ≤ edgeHeight a b w.1 := by
  cases k with
  | point c => exact (pointChord_clear c hab hw hx).le
  | tangent c d g => exact chord_of_support g.edge hw hab g.leftClear g.rightClear hx
  | boundaryRight g =>
    exact chord_of_support g.innerEdge hw hab g.selectedClear
      (chord_edge_eq g.innerEdge.2.2.1 g.equalityOnEdge).ge hx
  | boundaryLeft g =>
    exact chord_of_support g.innerEdge hw hab
      (chord_edge_eq g.innerEdge.2.2.1 g.equalityOnEdge).ge g.selectedClear hx
  | trivial c d e a b ha hb _ _ =>
    exact chord_of_support e hw hab (chord_edge_eq e.2.2.1 ha).ge (chord_edge_eq e.2.2.1 hb).ge hx
  | pastRight a b _ _ col top =>
    have eq := (VertexRays.closure_x_le col hw).antisymm hx.1
    simpa [eq,edgeHeight] using top w hw eq
  | pastLeft a b _ _ col top =>
    have eq := hx.2.antisymm (VertexRays.closure_x_ge col hw)
    have height := (chord_edge_eq hab (right_mem_segment ℝ a b)).symm
    rw [eq,height]
    exact top w hw eq

end DCH
