module
public import DCH.Unified.Merger.SpineCore.PivotWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Seek
open DCH.Merger DisjointCore DisjointCoreWindow Overlay Historical Set Init
open Cross (Stu Model Joint Describes)
open PerturbCmp
open scoped Classical

variable {τ : Params} {I A : Inputs} {x : Data} {c : Columns} {b d : Bool}
  {root : ℕ} {base : TieBookWrapper.Heap} {o : OwnerRec}
  {a u : Point}

open DisjointCoreFront (owners owner_span)

theorem side_or_not (b d : Bool) (ne : d ≠ !b) : d = b := by
  cases b <;> cases d <;> simp_all

theorem stu_union (A : Inputs) (d : Bool) : Stu A d ∪ Stu A (!d) = A.points := by
  cases d
  · rfl
  exact Finset.union_comm ..

theorem owner_crossing_unique (m : Model τ A I x c) (graph : Graph x root base)
    (mo : o ∈ owners x) (w : Joint A d) (desc : Describes τ o d w)
    {e : Point} (el : e ∈ upperHull A.left.toFinset) (er : e ∈ upperHull A.right.toFinset)
    (within : e.1 ∈ Icc (o.left.eval τ).1 (o.right.eval τ).1) : e = w.e.point := by
  have vertices := (owner_span graph m.cert m.pad.legal mo).1
  obtain ⟨s,ms,hs⟩ := List.mem_filterMap.mp mo
  obtain ⟨opp,_⟩ := m.cert.sources s ms o hs
  rw [←stu_union A d] at vertices
  have own_sides : o.left.eval τ ∈ Stu A d ∧ o.right.eval τ ∈ Stu A (!d) := by
    obtain ⟨d,md⟩ : ∃ d, s ∈ x.archive d := (List.mem_append.mp ms).elim
      (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp md
    obtain ⟨_,ml,mr,_,_⟩ := ((graph.resident d).rows i hi).2.2.2.2 o hs
    have mem (v : Loc) (mv : v ∈ x.all) : v.eval τ ∈ Stu A v.side := by
      obtain ⟨_,_,hit,_⟩ := DisjointCoreFront.locate_node graph mv
      exact List.mem_toFinset.mpr (by rw [←(m.cert.directions v.side).source]; exact List.mem_map_of_mem (List.mem_of_getElem? hit))
    exact ⟨desc.side ▸ mem _ ml,(opp.trans (congrArg Bool.not desc.side)) ▸ mem _ mr⟩
  obtain ⟨p,q,nest⟩ := m.nest
  have dom := nest.common el er
  have oe := Compare.on_line w.e.edge.2.2.1 w.e.along
  have oi := Compare.on_line w.i.edge.2.2.1 w.i.along
  have col := w.i.column
  rw [w.same] at oi col
  have run
      (hs : e ∈ upperHull (Stu A d)) (ht : e ∈ upperHull (Stu A (!d)))
      (ds : InnerSpan (UpperChain (Stu A d)) e.1)
      (dt : InnerSpan (UpperChain (Stu A (!d))) e.1) :=
    transverse_unique_under_bridge vertices own_sides.1 own_sides.2 desc.between
      w.e.edge w.i.edge w.e.column col oe oi w.slope hs ht ds dt within
  rcases Bool.eq_false_or_eq_true d with h|h
  · exact run (h.symm ▸ er) (congrArg Bool.not h |>.symm ▸ el)
      (h.symm ▸ dom.2) (congrArg Bool.not h |>.symm ▸ dom.1)
  · exact run (h.symm ▸ el) (congrArg Bool.not h |>.symm ▸ er)
      (h.symm ▸ dom.1) (congrArg Bool.not h |>.symm ▸ dom.2)

/-- Every opening equality is represented by the owner of its mixed union edge. -/
theorem opening_owner (m : Model τ A I x c) (graph : Graph x root base)
    (w : Joint A (!b)) :
    ∃ o ∈ owners x, Describes τ o (!b) w := by
  have el := Compare.on_line w.e.edge.2.2.1 w.e.along
  have il := Compare.on_line w.i.edge.2.2.1 w.i.along
  have ic := w.i.column
  rw [w.same] at il ic
  obtain ⟨⟨l,r⟩,adj,within,mixed⟩ := (transverse_crossing_bridge w.e.edge w.i.edge
    w.e.column ic el il (ne_of_lt w.slope)).exists
  have bridge : (l,r) ∈ (initialBridges A.left A.right).1 := by
    apply (initialBridges_correct A m.pad.legal _ _).mpr
    refine ⟨stu_union A (!b) ▸ adj,?_⟩
    have colors : Mixed A.left.toFinset A.right.toFinset l r := by
      cases b
      · exact mixed.symm
      · exact mixed
    rcases colors with ⟨_,left,_,right⟩|⟨_,left,right,_⟩
    · have rleft : r ∉ A.left := fun mem => right (List.mem_toFinset.mpr mem)
      simpa [Merger.chooseSide,Inputs.side,rleft,List.mem_toFinset] using left
    · have rleft : r ∈ A.left := List.mem_toFinset.mp right
      simpa [Merger.chooseSide,Inputs.side,rleft,List.mem_toFinset] using left
  obtain ⟨o,mo,edge⟩ := List.mem_map.mp (m.cert.bridges.mem_iff.mpr bridge)
  obtain ⟨v,desc⟩ := m.describe mo
  have front (d : Bool) : w.e.point ∈ upperHull (Stu A d) := by
    by_cases same : d = !b
    · rw [same]; exact w.e.front
    have dn : d = b := by cases b <;> cases d <;> simp_all
    rw [dn,←w.same]
    simpa using w.i.front
  have eq : w.e.point = v.e.point := owner_crossing_unique m graph mo v desc (front false) (front true) (by
    have e := congrArg (fun p : Point × Point => p.1.1) edge
    have f := congrArg (fun p : Point × Point => p.2.1) edge
    exact ⟨e.le.trans within.1.le,within.2.le.trans f.ge⟩)
  have side : o.left.side = !b := by
    by_contra ne
    have impossible {d : Bool} (v : Joint A d) (same : d = b) (eq : w.e.point = v.e.point) : False := by
      subst d
      have same := Cross.at_column v.i.edge (e:=w.e) (by
        rw [eq,←v.same]
        exact Ioo_subset_Icc_self v.i.column)
      have rev : Stu A (!(!b)) = Stu A b := congrArg (Stu A) (Bool.not_not b)
      let e' : EdgeEquality (Stu A b) (Stu A (!b)) ∅ :=
        ⟨w.i.point,w.i.l,w.i.r,rev ▸ w.i.edge,w.i.along,w.i.column,w.i.facing⟩
      have other := Cross.at_column (e:=e') v.e.edge (by
        change w.i.point.1 ∈ Icc v.e.l.1 v.e.r.1
        rw [w.same,eq]
        exact Ioo_subset_Icc_self v.e.column)
      change v.e.l = w.i.l ∧ v.e.r = w.i.r at other
      have slope := v.slope
      unfold Axis.Opens at slope
      rw [same.1,same.2,other.1,other.2] at slope
      exact lt_asymm w.slope slope
    exact impossible v (side_or_not b _ ne) eq
  -- The side equality transports the endpoint labels as well as the slopes.
  have finish {d : Bool} (v : Joint A d) (desc : Describes τ o d v)
      (e : d = !b) (eq : w.e.point = v.e.point) : Describes τ o (!b) w := by
    subst d
    have same := Cross.at_column v.e.edge (e:=w.e) (by rw [eq]; exact Ioo_subset_Icc_self v.e.column)
    have other := Cross.at_column v.i.edge (e:=w.i) (by
      rw [w.same,eq,←v.same]; exact Ioo_subset_Icc_self v.i.column)
    exact ⟨desc.side,desc.left.trans same.1,desc.right.trans other.2,eq.symm ▸ desc.between⟩
  exact ⟨o,mo,finish v desc side eq⟩

/-- On the same original edge the opposite roof stays strictly below the
edge to the right of an opening crossing. -/
theorem opening_below (P : PairAt τ A x b) (w : Joint A (!b))
    {t : ℝ} (later : w.e.point.1 < t) (inside : t ∈ Icc w.i.l.1 w.i.r.1)
    (range : t ∈ Icc P.e.point.1 P.f.point.1) :
    roof (UpperChain (Stu A (!b))) t < roof (UpperChain (Stu A b)) t := by
  let p : Point := (t,roof (UpperChain (Stu A (!b))) t)
  have mp : p ∈ upperClosure (Stu A (!b)) :=
    closure_iff_roof.mpr ⟨Rim.span (P.strip.domains _ range).1,le_rfl⟩
  have bound := upperEdge_support w.e.edge p mp
  change roof (UpperChain (Stu A (!b))) t ≤ _ at bound
  have high := edge_roof w.i.edge inside
  have ht : roof (UpperChain (Stu A b)) t = edgeHeight w.i.l w.i.r t := by
    simp only [Bool.not_not] at high
    exact high
  rw [ht]
  have l := Compare.on_line w.e.edge.2.2.1 w.e.along
  have r := Compare.on_line w.i.edge.2.2.1 w.i.along
  rw [w.same] at r
  have slope : edgeSlope w.e.l w.e.r < edgeSlope w.i.l w.i.r := w.slope
  unfold edgeHeight at bound l r ⊢
  nlinarith [mul_pos (sub_pos.mpr slope) (sub_pos.mpr later)]

end DCH.Unified.Merger.SpineCore.Seek
