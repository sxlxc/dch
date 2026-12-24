module

public import DCH.Merger.SiteBoundary
public import DCH.Merger.GapCut
public import DCH.Merger.InvertedStreak
import Mathlib.Tactic

/-! Ordinary finite columns of a hypothesized site, including undiscovered
changes of polarity. The polygonal representation of the clipped outer
chain and the incident edge cursors are data of the site. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "B" => clippedRegion (upperClosure T) H
local notation "A" => UpperChain S
local notation "D" => UpperChain U

structure RoofSite (S T U : Finset Point) (H : Finset Shortcut) (lo hi : ℝ) : Prop where
  clipped : upperClosure U = clippedRegion (upperClosure T) H
  outerSpan : ∀ x ∈ Icc lo hi, InnerSpan (UpperChain U) x
  innerSpan : ∀ x ∈ Icc lo hi, Spans (UpperChain S) x
  ordinary : ∀ v ∈ upperVertices S, v.1 ∈ Icc lo hi → v ∉ frontier (clippedRegion (upperClosure T) H)

namespace RoofSite

theorem restrict {lo hi a b : ℝ} (s : RoofSite S T U H lo hi) (l : lo ≤ a) (r : b ≤ hi) :
    RoofSite S T U H a b := ⟨s.clipped,fun x hx => s.outerSpan x ⟨l.trans hx.1,hx.2.trans r⟩,
    fun x hx => s.innerSpan x ⟨l.trans hx.1,hx.2.trans r⟩,
    fun v h hx => s.ordinary v h ⟨l.trans hx.1,hx.2.trans r⟩⟩

theorem span {lo hi} (s : RoofSite S T U H lo hi) {x : ℝ} (h : x ∈ Icc lo hi) : Spans D x := by
  obtain ⟨⟨a,ha,l⟩,⟨b,hb,r⟩⟩ := s.outerSpan x h
  exact ⟨⟨a,ha,l.le⟩,⟨b,hb,r.le⟩⟩

theorem vertex_height {v : Point} (h : v ∈ upperVertices S) : v.2 = roof A v.1 := by
  obtain ⟨domain,hv⟩ := closure_iff_roof.mp h.1
  exact hv.antisymm (upperVertex_top h (closure_iff_roof.mpr ⟨domain,le_rfl⟩))

theorem frontier_height {lo hi} (s : RoofSite S T U H lo hi) {z : Point} (on : z ∈ frontier B)
    (x : z.1 ∈ Icc lo hi) : z.2 = roof D z.1 := by
  rw [←s.clipped,frontier,(isClosed_upperClosure U).closure_eq] at on
  have mem := closure_iff_roof.mp on.1
  exact mem.2.antisymm (le_of_not_gt (fun lt => on.2 (interior_iff_roof.mpr ⟨s.outerSpan _ x,lt⟩)))

theorem invert_or_select {lo hi} (s : RoofSite S T U H lo hi) {v : Point} (vertex : v ∈ upperVertices S)
    (x : v.1 ∈ Icc lo hi) : v ∈ interior B ∨ roof D v.1 < roof A v.1 := by
  by_cases ok : v ∈ interior B
  · exact .inl ok
  · refine .inr ?_
    rw [←vertex_height vertex]
    have no := s.ordinary _ vertex x
    rw [←s.clipped,frontier,(isClosed_upperClosure U).closure_eq] at no
    rw [←s.clipped] at ok
    exact lt_of_not_ge (fun hy => no ⟨closure_iff_roof.mpr ⟨s.span x,hy⟩,ok⟩)

theorem endpoint_height {lo hi} (s : RoofSite S T U H lo hi) (p : SiteEnd S T H)
    (h : p.point.1 ∈ Icc lo hi) : roof A p.point.1 ≤ roof D p.point.1 := by
  cases p with
  | selected c =>
    have inner := c.inside
    rw [←s.clipped] at inner
    exact (vertex_height c.rays.vertex).symm ▸ (interior_iff_roof.mp inner).2.le
  | equality e =>
    have x := s.frontier_height e.facing h
    have edgeVal : e.point.2 = edgeHeight e.l e.r e.point.1 := by
      obtain ⟨a,b,_,_,sum,eq⟩ := e.along
      rw [←eq]
      change a*e.l.2+b*e.r.2 = edgeHeight e.l e.r (a*e.l.1+b*e.r.1)
      unfold edgeHeight edgeSlope
      field_simp [(sub_pos.mpr e.edge.2.2.1).ne']
      linear_combination e.l.1*e.r.2 * -sum + e.l.2*e.r.1 * sum
    have inside : (e.point.1,roof A e.point.1) ∈ upperClosure S := closure_iff_roof.mpr ⟨s.innerSpan _ h,le_rfl⟩
    exact (upperEdge_support e.edge _ inside).trans (edgeVal.symm.trans x).le

/-- Produce all fields of a finite-edge equality endpoint from the result
of either scan. Strict incidence follows from the no-vertex-on-equality
condition rather than a postulated crossing record. -/
theorem equality_record {lo hi} (s : RoofSite S T U H lo hi) {z : Point}
    (meet : RoofMeeting A D lo hi z) : ∃ e : EdgeEquality S T H, e.point = z := by
  obtain ⟨x,y,zHeight⟩ := meet
  have front : z ∈ frontier B := by
    rw [←s.clipped]
    apply (upperHull_iff_graph_or_ray z).mpr
    exact .inl ((graph_roof (upperChain_increasing U) z).mpr ⟨s.span x,zHeight⟩)
  obtain ⟨piece,inList,on⟩ := (graph_roof (upperChain_increasing S) z).mpr ⟨s.innerSpan _ x,y⟩
  obtain ⟨left,eq|adj⟩ := edge_shape (upperChain_increasing S) inList
  · have xpos := on.1
    rw [←eq] at xpos
    have same := Edge.at_left on (xpos.2.antisymm xpos.1)
    exact (s.ordinary z (same ▸ mem_upperChain.mp left) x front).elim
  · have edge : Adjacent (upperVertices S) piece.l piece.r := by
      simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using adj
    have nzl : piece.l.1 < z.1 := lt_of_le_of_ne on.1.1 fun eq =>
      s.ordinary z (Edge.at_left on eq.symm ▸ edge.1) x front
    have nzr : z.1 < piece.r.1 := by
      apply lt_of_le_of_ne on.1.2
      intro eq
      have val := Edge.on_right (e := piece) (.inl edge.2.2.1)
      have same : z = piece.r := Prod.ext eq (on.2.trans ((congrArg (edgeHeight piece.l piece.r) eq).trans val.2.symm))
      exact s.ordinary z (same ▸ edge.2.1) x front
    exact ⟨⟨z,_,_,edge,openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight nzl nzr on.2),
      ⟨nzl,nzr⟩,front⟩,rfl⟩

end RoofSite
end DCH.Merger
