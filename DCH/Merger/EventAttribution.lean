module

public import DCH.Merger.TaggedEvents
public import DCH.Merger.SourceTags
import Mathlib.Tactic

/-! The geometric meaning of every directed event produced at creation.
The half-open conventions assign two different incident bridges to the
two directions at a singleton, even though the equality point coincides. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

def ExtremeX (S : Finset Point) (d : Bool) (p : Point) :=
  ∀ q ∈ S, if d then p.1 ≤ q.1 else q.1 ≤ p.1

theorem endpoint_spec {S : Finset Point} (d : Bool) (p : Point) :
    endpoint (UpperChain S) d = some p ↔ p ∈ upperVertices S ∧ ExtremeX S d p := by
  let L := UpperChain S
  have ord : L.Pairwise (fun p q => p.1 ≤ q.1) := (upperChain_increasing _).imp (fun h => h.le)
  by_cases empty : L=[]
  · have no : p ∉ upperVertices S := fun h => List.not_mem_nil (empty ▸ (show p ∈ L from mem_upperChain.mpr h))
    cases d <;> simp [endpoint,show UpperChain S=[] from empty,no]
  let t := if d then L.head empty else L.getLast empty
  have ans : endpoint L d=some t := by cases d <;> simp [endpoint,t,List.head?_eq_some_head empty,List.getLast?_eq_some_getLast empty]
  have mem : t ∈ L := by cases d <;> simp [t]
  have v := mem_upperChain.mp mem
  have extreme : ExtremeX S d t := by
    intro q hq
    obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := vertex_span_of_inputs hq hq
    cases d with
    | false => exact bx.trans (ord.rel_getLast_of_rel_getLast_getLast (mem_upperChain.mpr hb) le_rfl)
    | true => exact (ord.rel_head_of_rel_head_head (mem_upperChain.mpr ha) le_rfl).trans ax
  change endpoint L d=_ ↔ _
  rw [ans,Option.some.injEq]
  constructor
  · rintro rfl; exact ⟨v,extreme⟩
  · rintro ⟨z,min⟩
    apply upperVertex_x_injective v z
    have one := extreme p (upperVertices_subset _ z)
    have two := min t (upperVertices_subset _ v)
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] at one two
    · exact two.antisymm one
    · exact one.antisymm two

private theorem inner_span {L : List Point} {x : ℝ} (h : InnerSpan L x) : Spans L x :=
  ⟨let ⟨p,m,le⟩ := h.1; ⟨p,m,le.le⟩,let ⟨p,m,le⟩ := h.2; ⟨p,m,le.le⟩⟩

theorem SideAt.contact {S T : Finset Point} {d p} (s : SideAt (UpperChain S) (UpperChain T) d p) :
    p ∈ upperHull S ∧ p ∈ upperHull T := by
  obtain ⟨tip,atEnd,inner,lower,rfl⟩ := s
  obtain ⟨tv,ext⟩ := (endpoint_spec ..).mp atEnd
  have inT := (closure_iff_roof.mp tv.1).1
  have tiph := RoofSite.vertex_height tv
  refine ⟨(upperHull_iff_graph_or_ray _).mpr (.inl ((graph_roof (upperChain_increasing S) _).mpr ⟨inner_span inner,rfl⟩)),
    (upperHull_iff_graph_or_ray _).mpr (.inr ⟨inT,?_,lower.le.trans tiph.le⟩)⟩
  rintro ⟨⟨l,hl,before⟩,r,hr,after⟩
  cases d with
  | false => exact after.not_ge (ext r (upperVertices_subset _ (mem_upperChain.mp hr)))
  | true => exact before.not_ge (ext l (upperVertices_subset _ (mem_upperChain.mp hl)))

theorem edge_graph {S : Finset Point} {a b q : Point} (e : Adjacent (upperVertices S) a b)
    (x : q.1 ∈ Ioo a.1 b.1) (y : q.2=edgeHeight a b q.1) : Graph (edges (UpperChain S)) q := by
  have cl := (mem_upperClosure_over_edge e ⟨x.1.le,x.2.le⟩).mpr y.le
  have h := closure_iff_roof.mp cl
  have roof := upperEdge_support e (q.1,Overlay.roof (UpperChain S) q.1) (closure_iff_roof.mpr ⟨h.1,le_rfl⟩)
  exact (graph_roof (upperChain_increasing S) _).mpr ⟨h.1,h.2.antisymm (roof.trans_eq y.symm)⟩

/-- The geometric classification maps to actual records of the full overlay. -/
theorem emitted_geometry {S T : Finset Point} {q : Point} (geo : EqualityGeometry S T q) :
    (Graph (edges (UpperChain S)) q ∧ Graph (edges (UpperChain T)) q) ∨
      ∃ d, SideAt (UpperChain S) (UpperChain T) d q := by
  cases geo with
  | finite a b c d ab cd ax bx ay by' _ => exact .inl ⟨edge_graph ab ax ay,edge_graph cd bx by'⟩
  | side dir a b tip e x y tv col above last =>
    have graph := (graph_roof (upperChain_increasing S) _).mp (edge_graph e x y)
    have low : roof (UpperChain S) tip.1 < tip.2 := lt_of_not_ge fun high => above (closure_iff_roof.mpr ⟨col ▸ graph.1,high⟩)
    refine .inr ⟨dir,tip,(endpoint_spec ..).mpr ⟨tv,?_⟩,?_,low,Prod.ext col.symm (graph.2.trans (congrArg _ col.symm))⟩
    · cases dir <;> simpa [ExtremeX] using last
    · rw [col]
      exact ⟨⟨a,mem_upperChain.mpr e.1,x.1⟩,b,mem_upperChain.mpr e.2.1,x.2⟩

def Tagged.Genuine (S T : Finset Point) (z : Tagged) :=
  (z.tag=.finite ∧ Graph (edges (UpperChain S)) z.point ∧ Graph (edges (UpperChain T)) z.point) ∨
  ∃ d : Bool, z.tag=(if d then .leftRay else .rightRay) ∧
    (SideAt (UpperChain S) (UpperChain T) d z.point ∨ SideAt (UpperChain T) (UpperChain S) d z.point)

theorem genuine_iff_emitted {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) (z : Tagged) :
    z.Genuine S T ↔ z ∈ finiteEvents (UpperChain S) (UpperChain T) ++ sideEvents (UpperChain S) (UpperChain T) := by
  rw [List.mem_append,finiteEvents_spec gp dis,sideEvents_spec,Tagged.Genuine]

theorem events_cover {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) (p : Point) :
    (∃ z : Tagged, z.Genuine S T ∧ z.point=p) ↔ p ∈ upperHull S ∧ p ∈ upperHull T := by
  constructor
  · rintro ⟨z,⟨_,ga,gb⟩|⟨_,_,s|s⟩,rfl⟩
    · exact ⟨(upperHull_iff_graph_or_ray _).mpr (.inl ga),(upperHull_iff_graph_or_ray _).mpr (.inl gb)⟩
    · exact s.contact
    · exact s.contact.symm
  · rintro ⟨sa,sb⟩
    rcases classify_equality gp dis sa sb with g|g
    · rcases emitted_geometry g with ⟨a,b⟩|⟨d,s⟩
      · exact ⟨⟨p,.finite⟩,.inl ⟨rfl,a,b⟩,rfl⟩
      · exact ⟨⟨p,_⟩,.inr ⟨d,rfl,.inl s⟩,rfl⟩
    · rcases emitted_geometry g with ⟨b,a⟩|⟨d,s⟩
      · exact ⟨⟨p,.finite⟩,.inl ⟨rfl,a,b⟩,rfl⟩
      · exact ⟨⟨p,_⟩,.inr ⟨d,rfl,.inr s⟩,rfl⟩

def Mixed (S T : Finset Point) (l r : Point) :=
  (l ∈ S ∧ l ∉ T ∧ r ∈ T ∧ r ∉ S) ∨ (l ∈ T ∧ l ∉ S ∧ r ∈ S ∧ r ∉ T)

theorem SideAt.mixed {S T : Finset Point} {d p} (s : SideAt (UpperChain S) (UpperChain T) d p) :
    ∃ e : Point × Point, Adjacent (upperVertices (S ∪ T : Finset Point)) e.1 e.2 ∧
      (if d then EventTag.leftRay else .rightRay).InSpan e.1 e.2 p.1 ∧ Mixed S T e.1 e.2 := by
  obtain ⟨tip,atEnd,inner,low,rfl⟩ := s
  obtain ⟨tv,ext⟩ := (endpoint_spec ..).mp atEnd
  have input := upperVertices_subset _ tv
  have above : tip ∉ upperClosure S := fun h => low.not_ge (closure_iff_roof.mp h).2
  cases d with
  | true =>
    obtain ⟨l,hl,lt⟩ := inner.1
    obtain ⟨edge,⟨adj,x,y,colors⟩,_⟩ := left_end_crossing_bridge input ext
      ⟨l,upperVertices_subset _ (mem_upperChain.mp hl),lt⟩ above
    exact ⟨edge,adj,⟨x,y⟩,.inl colors⟩
  | false =>
    obtain ⟨r,hr,gt⟩ := inner.2
    obtain ⟨edge,⟨adj,x,y,colors⟩,_⟩ := right_end_crossing_bridge input ext
      ⟨r,upperVertices_subset _ (mem_upperChain.mp hr),gt⟩ above
    exact ⟨edge,adj,⟨x,y⟩,.inr colors⟩

theorem Tagged.unique_bridge {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {z : Tagged} (g : z.Genuine S T) : ∃! edge : Point × Point,
      Adjacent (upperVertices (S ∪ T : Finset Point)) edge.1 edge.2 ∧
      z.tag.InSpan edge.1 edge.2 z.point.1 ∧ Mixed S T edge.1 edge.2 := by
  suffices h : ∃ edge : Point × Point, Adjacent (upperVertices (S ∪ T : Finset Point)) edge.1 edge.2 ∧
      z.tag.InSpan edge.1 edge.2 z.point.1 ∧ Mixed S T edge.1 edge.2 by
    obtain ⟨e,he⟩ := h
    exact ⟨e,he,fun b hb => event_edge_unique upperVertex_x_injective hb.1 he.1 z.tag hb.2.1 he.2.1⟩
  rcases g with ⟨tg,⟨a,ha,xa⟩,b,hb,xb⟩ | ⟨d,tg,s|s⟩
  · have rev : GeneralPosition (T ∪ S : Finset Point) := by rwa [Finset.union_comm]
    obtain ⟨ab,x⟩ := proper_edge gp dis ha xa ((upperHull_iff_graph_or_ray _).mpr (.inl ⟨b,hb,xb⟩))
    obtain ⟨cd,y⟩ := proper_edge rev dis.symm hb xb ((upperHull_iff_graph_or_ray _).mpr (.inl ⟨a,ha,xa⟩))
    obtain ⟨e,⟨adj,span,side⟩,_⟩ := transverse_crossing_bridge ab cd x y xa.2 xb.2 (crossing_slopes gp dis ab cd xa.2 xb.2)
    exact ⟨e,adj,tg ▸ span,side⟩
  · simpa [tg] using s.mixed
  · obtain ⟨e,adj,span,mixed⟩ := s.mixed
    exact ⟨e,by rwa [Finset.union_comm] at adj,by simpa [tg] using span,mixed.symm⟩

end DCH.Merger.Overlay
