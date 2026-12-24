module

public import DCH.Merger.ChangedArc
import Mathlib.Tactic

/-! The incidence bound on an edited pair of edges from the represented
geometry of the clipped chain (§4.7, Lemma 14). -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

/-- The retained part of an original edge and the replacement chord carried
by a shortcut are pieces of the clipped upper boundary. Empty retained
parts have no descriptor. A shortcut interval spans its two cutting
points in traversal order, using the orientation of the vertical sides. -/
structure ClippedArc (T : Finset Point) (H : Finset Shortcut) where
  leftX : ℝ
  originalLeft : Set (ℝ ×ₗ ℝ)
  originalRight : Set (ℝ ×ₗ ℝ)
  originalLeftInterval : originalLeft.OrdConnected
  originalRightInterval : originalRight.OrdConnected
  adjacent : (originalLeft ∩ originalRight).Nonempty
  cutArc : Shortcut → Set (ℝ ×ₗ ℝ)
  cutInterval : ∀ h ∈ H, (cutArc h).OrdConnected
  segment : Shortcut → OuterPiece (clippedRegion (upperClosure T) H)
  retainedLeft : Option (OuterPiece (clippedRegion (upperClosure T) H))
  retainedRight : Option (OuterPiece (clippedRegion (upperClosure T) H))
  /-- Allows a second descriptor at a shared endpoint. -/
  cutPiece : ∀ h ∈ H, ∀ p ∈ frontier (clippedRegion (upperClosure T) H),
    arcKey leftX p ∈ cutArc h → p ∈ (segment h).carrier
  leftPiece : ∀ p ∈ frontier (clippedRegion (upperClosure T) H),
    arcKey leftX p ∈ originalLeft →
    (∃ k ∈ retainedLeft, p ∈ k.carrier) ∨ (∃ h ∈ H, arcKey leftX p ∈ cutArc h)
  rightPiece : ∀ p ∈ frontier (clippedRegion (upperClosure T) H),
    arcKey leftX p ∈ originalRight →
    (∃ k ∈ retainedRight, p ∈ k.carrier) ∨ (∃ h ∈ H, arcKey leftX p ∈ cutArc h)

namespace ClippedArc
variable {T : Finset Point} {H : Finset Shortcut}

def adjacentArc (a : ClippedArc T H) := a.originalLeft ∪ a.originalRight
def crossed (a : ClippedArc T H) := H.filter (fun h => (a.adjacentArc ∩ a.cutArc h).Nonempty)
def affectedArc (a : ClippedArc T H) := a.adjacentArc ∪ ⋃ h ∈ a.crossed,a.cutArc h

def affectedPieces (a : ClippedArc T H) : Finset (OuterPiece (clippedRegion (upperClosure T) H)) :=
  a.retainedLeft.toFinset ∪ a.retainedRight.toFinset ∪ a.crossed.image a.segment

private theorem interval_union {α : Type*} [LinearOrder α] {u v : Set α}
    (hu : u.OrdConnected) (hv : v.OrdConnected) (hi : (u ∩ v).Nonempty) : (u ∪ v).OrdConnected := by
  have hh := ordConnected_attach u hu (fun _ : Unit => v) {()}
    (fun _ _ => hv) (fun _ _ => hi)
  have he : (⋃ i ∈ ({()} : Finset Unit), (fun _ : Unit => v) i) = v := by
    ext x; simp
  rwa [he] at hh

theorem affectedInterval (a : ClippedArc T H) : a.affectedArc.OrdConnected := by
  apply ordConnected_attach _ (interval_union a.originalLeftInterval a.originalRightInterval a.adjacent)
  · exact fun _ h => a.cutInterval _ (Finset.mem_filter.mp h).1
  · exact fun _ h => (Finset.mem_filter.mp h).2

theorem covered (a : ClippedArc T H) {p : Point} (hp : p ∈ frontier (clippedRegion (upperClosure T) H))
    (hx : arcKey a.leftX p ∈ a.affectedArc) : ∃ k ∈ a.affectedPieces, p ∈ k.carrier := by
  have useCut (h : Shortcut) (hm : h ∈ a.crossed) (hx : arcKey a.leftX p ∈ a.cutArc h) :
      ∃ k ∈ a.affectedPieces, p ∈ k.carrier :=
    ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm),
      a.cutPiece h (Finset.mem_filter.mp hm).1 p hp hx⟩
  rcases hx with h | h
  · have cut (hx : ∃ h ∈ H, arcKey a.leftX p ∈ a.cutArc h) : ∃ k ∈ a.affectedPieces, p ∈ k.carrier := by
      obtain ⟨s,hs,hh⟩ := hx
      exact useCut s (Finset.mem_filter.mpr ⟨hs,_,h,hh⟩) hh
    rcases h with hl | hr
    · rcases a.leftPiece p hp hl with ⟨k,hk,hm⟩ | hh
      · exact ⟨k,Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa using hk)),hm⟩
      · exact cut hh
    · rcases a.rightPiece p hp hr with ⟨k,hk,hm⟩ | hh
      · exact ⟨k,Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa using hk)),hm⟩
      · exact cut hh
  · obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp h
    exact useCut s hs hm

theorem pieceCount (a : ClippedArc T H) :
    a.affectedPieces.card ≤ 2+a.crossed.card := by
  have hl : a.retainedLeft.toFinset.card ≤ 1 := by cases he : a.retainedLeft <;> simp
  have hr : a.retainedRight.toFinset.card ≤ 1 := by cases he : a.retainedRight <;> simp
  have := Finset.card_union_le a.retainedLeft.toFinset a.retainedRight.toFinset
  have := Finset.card_union_le (a.retainedLeft.toFinset ∪ a.retainedRight.toFinset) (a.crossed.image a.segment)
  have := Finset.card_image_le (s := a.crossed) (f := a.segment)
  dsimp [affectedPieces]
  omega

end ClippedArc

/-- Paper Lemma 14 for a represented clipped subchain. The two original edge
remnants and all line intersections are linked to a pair of actual incident
pieces. Nonoverlapping original shortcut extents imply the numerical bound. -/
theorem atMostElevenAffectedSelected {S T : Finset Point} {H : Finset Shortcut}
    (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint PointCertificate.interval)
    (a : ClippedArc T H) {r : Point} {x y : Option Point}
    (rMem : r ∈ upperClosure T)
    (xMem : ∀ p, x = some p → p ∈ upperClosure T) (yMem : ∀ p, y = some p → p ∈ upperClosure T)
    (disjointCuts : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    (intersects : ∀ h ∈ a.crossed, h.meets (incidentPiece r x) ∨ h.meets (incidentPiece r y)) :
    (Q.filter fun c => arcKey a.leftX c.left ∈ a.affectedArc ∨
      arcKey a.leftX c.right ∈ a.affectedArc).card ≤ 11 := by
  have hc := atMostThreeShortcuts rMem xMem yMem H disjointCuts
  have hs : a.crossed ⊆ H.filter (fun h => h.meets (incidentPiece r x) ∨ h.meets (incidentPiece r y)) :=
    fun h hh => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1,intersects h hh⟩
  have := Finset.card_le_card hs
  have := a.pieceCount
  apply PointCertificate.origins_on_five_piece_arc Q hd a.affectedPieces (by omega) _ _ a.affectedInterval
  intro c _ p hp hx
  rcases Finset.mem_insert.mp hp with eq | h
  · exact a.covered (eq ▸ c.leftExit) hx
  · exact a.covered ((Finset.mem_singleton.mp h) ▸ c.rightExit) hx

end DCH
