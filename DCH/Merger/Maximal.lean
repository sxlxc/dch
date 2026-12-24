module

public import DCH.Merger.Gap
import Mathlib.Tactic

/-! An ordinary gap between consecutive selected points of the same streak.
Find the adjacent red/blue handoff on the entire list of strict inner vertices. -/

@[expose] public section
noncomputable section
namespace DCH
open Set

namespace PointCertificate

theorem exists_at {S T : Finset Point} {H : Finset Shortcut} {v : Point}
    (hv : v ∈ upperVertices S) (hi : v ∈ interior (clippedRegion (upperClosure T) H)) :
    ∃ c : PointCertificate S T H, c.origin = v := by
  obtain ⟨r⟩ := VertexRays.exists_at hv
  obtain ⟨a,ha,b,hb,_,hf,_,hg⟩ := r.exits hi
  exact ⟨⟨v,r,hi,a,b,ha,hb,(hf _ ha.le).mpr rfl,(hg _ hb.le).mpr rfl⟩,rfl⟩

/-- Maximality is quantified over every geometrically eligible point. Closed
interval overlap is the exact obstruction to adding its certificate. -/
def Maximal {S T : Finset Point} {H : Finset Shortcut} (Q : Finset (PointCertificate S T H)) : Prop :=
  (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval ∧
  ∀ c : PointCertificate S T H, ∃ d ∈ Q, (c.interval ∩ d.interval).Nonempty

end PointCertificate

theorem exists_adjacent_transition {S : Finset Point} {p q : Point}
    (hp : p ∈ upperVertices S) (hq : q ∈ upperVertices S) (hpq : p.1 < q.1)
    (red blue : Point → Prop)
    (hr : red p) (hn : ¬ red q)
    (hc : ∀ v ∈ upperVertices S, v.1 ∈ Icc p.1 q.1 → red v ∨ blue v) :
    ∃ c d, Adjacent (upperVertices S) c d ∧
      c.1 ∈ Icc p.1 q.1 ∧ d.1 ∈ Icc p.1 q.1 ∧ red c ∧ blue d := by
  classical
  let L := (vertexFinset S).filter fun v => v.1 ∈ Icc p.1 q.1 ∧ red v
  have pn : p ∈ L := Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hp,⟨le_rfl,hpq.le⟩,hr⟩
  obtain ⟨c,hc',hm⟩ := L.exists_max_image Prod.fst ⟨_,pn⟩
  obtain ⟨hcV,hcl,hcr⟩ := Finset.mem_filter.mp hc'
  have cV := mem_vertexFinset.mp hcV
  have hcq : c.1 < q.1 := lt_of_le_of_ne hcl.2 (fun h => hn ((upperVertex_x_injective cV hq h) ▸ hcr))
  let R := (vertexFinset S).filter fun v => c.1 < v.1
  have qn : q ∈ R := Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hq,hcq⟩
  obtain ⟨d,hd,hdmin⟩ := R.exists_min_image Prod.fst ⟨_,qn⟩
  obtain ⟨hdV,hxcd⟩ := Finset.mem_filter.mp hd
  have dV := mem_vertexFinset.mp hdV
  have hdx : d.1 ∈ Icc p.1 q.1 := ⟨hcl.1.trans hxcd.le,hdmin _ qn⟩
  refine ⟨c,d,⟨cV,dV,hxcd,fun w hw hx => hdmin _ (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hw,hx⟩)⟩,
    hcl,hdx,hcr,(hc d dV hdx).resolve_left ?_⟩
  exact fun hred => hxcd.not_ge (hm _ (Finset.mem_filter.mpr ⟨hdV,hdx,hred⟩))

/-- In the open slab between two consecutive selected origins, a blocked
candidate overlaps the immediate left or right selected extent. -/
theorem neighbor_overlap {S T : Finset Point} {H : Finset Shortcut}
    {Q : Finset (PointCertificate S T H)} (hm : PointCertificate.Maximal Q)
    (p q c : PointCertificate S T H)
    (neighbors : ∀ v ∈ Q, v.origin.1 ≤ p.origin.1 ∨ q.origin.1 ≤ v.origin.1) :
    c.left.1 ≤ p.right.1 ∨ q.left.1 ≤ c.right.1 := by
  obtain ⟨s,hs,z,hz,hz'⟩ := hm.2 c
  rcases neighbors s hs with hl | hr
  · left
    rcases eq_or_lt_of_le hl with he | lt
    · have heq := upperVertex_x_injective s.rays.vertex p.rays.vertex he
      have eqR := (s.rays.directions_congr p.rays heq).2
      have hroot (t : ℝ) : s.rays.rightPoint t = p.rays.rightPoint t := by
        simp [VertexRays.rightPoint,eqR,heq]
      obtain ⟨_,_,a,_,_,_,_,hpa⟩ := p.rays.exits p.inside
      have hs' := s.rightExit
      rw [hroot] at hs'
      have htime := ((hpa _ s.rightPos.le).mp hs').trans ((hpa _ p.rightPos.le).mp p.rightExit).symm
      have he' : s.right = p.right := by rw [PointCertificate.right,hroot,htime]
      exact hz.1.trans (hz'.2.trans_eq (congrArg Prod.fst he'))
    · exact hz.1.trans (hz'.2.trans (s.right_exit_mono p lt))
  · right
    rcases eq_or_lt_of_le hr with he | lt
    · have heq := upperVertex_x_injective s.rays.vertex q.rays.vertex he.symm
      have eqL := (s.rays.directions_congr q.rays heq).1
      have hroot (t : ℝ) : s.rays.leftPoint t = q.rays.leftPoint t := by
        simp [VertexRays.leftPoint,eqL,heq]
      obtain ⟨a,_,_,_,_,hqa,_,_⟩ := q.rays.exits q.inside
      have hs' := s.leftExit
      rw [hroot] at hs'
      have htime := ((hqa _ s.leftPos.le).mp hs').trans ((hqa _ q.leftPos.le).mp q.leftExit).symm
      have he' : s.left = q.left := by rw [PointCertificate.left,hroot,htime]
      exact (congrArg Prod.fst he').symm.trans_le (hz'.1.trans hz.2)
    · exact (q.left_exit_mono s lt).trans (hz'.1.trans hz.2)

/-- Every ordinary gap between successive selected origins in a single
interior streak admits a tangent witness on consecutive inner vertices. -/
theorem maximalFamily_ordinaryGap {S T : Finset Point} {H : Finset Shortcut}
    (Q : Finset (PointCertificate S T H)) (hm : PointCertificate.Maximal Q)
    (p q : PointCertificate S T H) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p.origin.1 < q.origin.1)
    (neighbors : ∀ v ∈ Q, v.origin.1 ≤ p.origin.1 ∨ q.origin.1 ≤ v.origin.1)
    (streak : ∀ v ∈ upperVertices S, v.1 ∈ Icc p.origin.1 q.origin.1 →
      v ∈ interior (clippedRegion (upperClosure T) H)) :
    Nonempty (TangentGap p q) := by
  let red := fun v => ∃ c : PointCertificate S T H, c.origin = v ∧ c.left.1 ≤ p.right.1
  let blue := fun v => ∃ d : PointCertificate S T H, d.origin = v ∧ q.left.1 ≤ d.right.1
  have hr : red p.origin := ⟨p,rfl,p.origin_mem.1.trans p.origin_mem.2⟩
  -- At equal origins the complete geometric witnesses, including exits, agree.
  have no (d : PointCertificate S T H) (heq : d.origin = q.origin) : ¬ d.left.1 ≤ p.right.1 := by
    have hroot (t : ℝ) : d.rays.leftPoint t = q.rays.leftPoint t := by
      simp [VertexRays.leftPoint,(d.rays.directions_congr q.rays heq).1,heq]
    obtain ⟨a,_,_,_,_,hf,_,_⟩ := q.rays.exits q.inside
    have hd' := d.leftExit
    rw [hroot] at hd'
    have ht := ((hf _ d.leftPos.le).mp hd').trans ((hf _ q.leftPos.le).mp q.leftExit).symm
    have hh : d.left = q.left := by rw [PointCertificate.left,hroot,ht]
    rw [hh]
    intro bad
    exact Set.disjoint_left.mp (hm.1 hp hq (fun he => hpq.ne (congrArg (fun c => c.origin.1) he)))
      (show q.left.1 ∈ p.interval from ⟨p.left_exit_mono q hpq,bad⟩)
      (show q.left.1 ∈ q.interval from ⟨le_rfl,q.origin_mem.1.trans q.origin_mem.2⟩)
  have hn : ¬ red q.origin := by rintro ⟨c,he,hc⟩; exact no c he hc
  have hc (v : Point) (hv : v ∈ upperVertices S) (hx : v.1 ∈ Icc p.origin.1 q.origin.1) : red v ∨ blue v := by
    obtain ⟨c,he⟩ := PointCertificate.exists_at hv (streak v hv hx)
    rcases neighbor_overlap hm p q c neighbors with hr' | hb'
    · exact Or.inl ⟨c,he,hr'⟩
    · exact Or.inr ⟨c,he,hb'⟩
  obtain ⟨x,y,e,hx,hy,⟨c,rfl,hcl⟩,⟨d,rfl,hdr⟩⟩ := exists_adjacent_transition
    p.rays.vertex q.rays.vertex hpq red blue hr hn hc
  exact tangentGap_of_transition p c d q e hx.1 hy.2 ((rightTest_iff p c).mpr hcl)
    ((leftTest_iff d q).mpr hdr)

end DCH
