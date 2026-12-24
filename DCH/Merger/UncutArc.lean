module

public import DCH.Geometry.Edges
public import DCH.Merger.Impact
import Mathlib.Tactic

/-! Damage on two adjacent unshortened upper edges. All supporting pieces
and their shared endpoint are constructed from the actual upper-chain data. -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

theorem clipped_empty_eq (T : Finset Point) :
    clippedRegion (upperClosure T) ∅ = upperClosure T := by simp [clippedRegion]

def SupportedEdge.ofAdjacent {T : Finset Point} {a b : Point} (e : Adjacent (upperVertices T) a b) :
    SupportedEdge (clippedRegion (upperClosure T) ∅) := by
  let m := edgeSlope a b
  let z := a.2 - m*a.1
  have ha := subset_upperClosure _ (upperVertices_subset _ e.1)
  have hb := subset_upperClosure _ (upperVertices_subset _ e.2.1)
  have hd := (sub_pos.mpr e.2.2.1).ne'
  refine ⟨a,b,m,z,e.2.2.1,by simpa only [clipped_empty_eq] using ha,by simpa only [clipped_empty_eq] using hb,?_,?_,?_⟩
  · dsimp [z]; ring
  · dsimp [z,m,edgeSlope]; field_simp; ring
  · intro q hq
    have h := upperEdge_support e q ((clipped_empty_eq T) ▸ hq)
    dsimp [edgeHeight] at h
    dsimp [m,z]
    linarith

/-- A point of the frontier in the open horizontal span of a supporting
edge lies on the finite edge, including cases when nearby cuts are present. -/
theorem SupportedEdge.mem_of_inside_span {T : Finset Point} {H : Finset Shortcut}
    (s : SupportedEdge (clippedRegion (upperClosure T) H)) {p : Point}
    (hp : p ∈ frontier (clippedRegion (upperClosure T) H)) (hx : p.1 ∈ Ioo s.a.1 s.b.1) :
    p ∈ segment ℝ s.a s.b := by
  have he := s.graph_of_frontier hp hx
  obtain ⟨hm,_⟩ := s.graph_mem (convex_clippedRegion (convex_upperClosure T) H) ⟨hx.1.le,hx.2.le⟩
  exact (show (p.1,s.slope*p.1+s.intercept) = p from Prod.ext rfl he.symm) ▸ hm

/-- If a supporting edge has a neighbor on either side, both endpoint
columns are internal to the entire hull. -/
theorem SupportedEdge.shared_frontier {T : Finset Point} {H : Finset Shortcut}
    (l r : SupportedEdge (clippedRegion (upperClosure T) H)) (common : l.b = r.a)
    {p : Point} (hp : p ∈ frontier (clippedRegion (upperClosure T) H))
    (hx : p.1 = l.b.1) : p = l.b := by
  let B := clippedRegion (upperClosure T) H
  have hd : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have hpB : p ∈ B := hd.closure_eq ▸ hp.1
  have htop := l.supports _ hpB
  have hlb := l.rightEq
  have heq : l.b.2 = r.slope*l.b.1 + r.intercept := by rw [common,r.leftEq]
  apply Prod.ext hx
  apply le_antisymm (by rw [hx,← hlb] at htop; exact htop)
  by_contra! hlow
  let V := {q : Point | l.a.1 < q.1 ∧ q.1 < r.b.1 ∧
    q.2 < l.slope*q.1+l.intercept ∧ q.2 < r.slope*q.1+r.intercept}
  have hop : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_snd (by fun_prop)).inter (isOpen_lt continuous_snd (by fun_prop))))
  apply hp.2
  apply mem_interior.mpr
  refine ⟨V,?_,hop,?_⟩
  · rintro q ⟨hl,hr,h₁,h₂⟩
    rcases le_total q.1 l.b.1 with h | h
    · exact clipped_below (l.graph_mem (convex_clippedRegion (convex_upperClosure T) H) ⟨hl.le,h⟩).2 rfl h₁.le
    · rw [common] at h
      exact clipped_below (r.graph_mem (convex_clippedRegion (convex_upperClosure T) H) ⟨h,hr.le⟩).2 rfl h₂.le
  · exact ⟨hx ▸ l.ordered,by rw [hx,common]; exact r.ordered,
      by rw [hx,← hlb]; exact hlow,by rw [hx,← heq]; exact hlow⟩

/-- Two adjacent interior finite edges of an unshortened chain have at most
five owners with an exit in their closed union, including all three columns
through the edge endpoints. -/
theorem uncutTwoEdgeDamage {S T : Finset Point} {a b c d e : Point}
    (ab : Adjacent (upperVertices T) a b) (bc : Adjacent (upperVertices T) b c)
    (cd : Adjacent (upperVertices T) c d) (de : Adjacent (upperVertices T) d e)
    (Q : Finset (PointCertificate S T ∅))
    (hd : (Q : Set (PointCertificate S T ∅)).PairwiseDisjoint PointCertificate.interval) :
    (Q.filter fun s => s.left.1 ∈ Icc b.1 d.1 ∨ s.right.1 ∈ Icc b.1 d.1).card ≤ 5 := by
  let A := SupportedEdge.ofAdjacent ab
  let B := SupportedEdge.ofAdjacent bc
  let C := SupportedEdge.ofAdjacent cd
  let D := SupportedEdge.ofAdjacent de
  let K : Finset (OuterPiece (clippedRegion (upperClosure T) ∅)) := {.edge B,.edge C}
  have cover {p : Point} (hp : p ∈ frontier (clippedRegion (upperClosure T) ∅))
      (hx : p.1 ∈ Icc b.1 d.1) : ∃ k ∈ K, p ∈ k.carrier := by
    have left (hs : p ∈ segment ℝ b c) : ∃ k ∈ K, p ∈ k.carrier :=
      ⟨.edge B,by simp [K],hs⟩
    have right (hs : p ∈ segment ℝ c d) : ∃ k ∈ K, p ∈ k.carrier :=
      ⟨.edge C,by simp [K],hs⟩
    rcases eq_or_lt_of_le hx.1 with hl | hl
    · have eq := A.shared_frontier B rfl hp hl.symm
      exact left (eq ▸ left_mem_segment ℝ _ _)
    rcases eq_or_lt_of_le hx.2 with hr | hr
    · have eq := C.shared_frontier D rfl hp hr
      exact right (eq ▸ right_mem_segment ℝ _ _)
    rcases lt_trichotomy p.1 c.1 with h | he | h
    · exact left (B.mem_of_inside_span hp ⟨hl,h⟩)
    · have eq := B.shared_frontier C rfl hp he
      exact left (eq ▸ right_mem_segment ℝ _ _)
    · exact right (C.mem_of_inside_span hp ⟨h,hr⟩)
  let U := ⋃ k ∈ K,k.carrier
  let L := Q.filter (fun s => s.left.1 ∈ Icc b.1 d.1)
  let R := Q.filter (fun s => s.right.1 ∈ Icc b.1 d.1)
  have hL : L ⊆ PointCertificate.leftHits Q U := by
    intro s hs
    obtain ⟨hq,hx⟩ := Finset.mem_filter.mp hs
    obtain ⟨k,hk,hm⟩ := cover s.leftExit hx
    exact Finset.mem_filter.mpr ⟨hq,mem_iUnion₂.mpr ⟨k,hk,hm⟩⟩
  have hR : R ⊆ PointCertificate.rightHits Q U := by
    intro s hs
    obtain ⟨hq,hx⟩ := Finset.mem_filter.mp hs
    obtain ⟨k,hk,hm⟩ := cover s.rightExit hx
    exact Finset.mem_filter.mpr ⟨hq,mem_iUnion₂.mpr ⟨k,hk,hm⟩⟩
  have hcnt := PointCertificate.hits_on_pieces Q hd K
  change (PointCertificate.leftHits Q U).card+(PointCertificate.rightHits Q U).card ≤ 4*K.card at hcnt
  have hk : K.card ≤ 2 := by
    have hi := Finset.card_insert_le (.edge B : OuterPiece _) {OuterPiece.edge C}
    simpa only [Finset.card_singleton] using hi
  have hslab := PointCertificate.origin_count_on_slab Q hd b.1 d.1
  change 2*(L ∪ R).card ≤ L.card+R.card+2 at hslab
  rw [show Q.filter (fun s => s.left.1 ∈ Icc b.1 d.1 ∨ s.right.1 ∈ Icc b.1 d.1) = L ∪ R by
    ext; simp [L,R]; tauto]
  have := Finset.card_le_card hL
  have := Finset.card_le_card hR
  omega

end DCH
