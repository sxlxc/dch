module

public import DCH.Merger.Machine.CertificateProductionCall

/-! Finite boundary rows from the sides of historical certificate bands.
Two bands meeting at an equality may each point to its supporting edges.
The extractor retains both occurrences until it differences the streams. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice Set Overlay CertificateEventDelta Historical
open scoped Classical

/-- The source edge stored at a band end and the opposing source edge
containing it. Only the four shell addresses are read by the program. -/
structure IncidentEdges {S T H} (e : EdgeEquality S T H) (p : Proposal) : Prop where
  left : p.a.point=e.l
  right : p.b.point=e.r
  opposing : Adjacent (upperVertices T) p.c.point p.d.point
  between : e.point.1∈Ioo p.c.point.1 p.d.point.1

theorem opposing_exists {S T H} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k∈H,k.Local (upperClosure S) (upperClosure T))
    (e : EdgeEquality S T H) (inner : InnerSpan (UpperChain T) e.point.1) :
    ∃ a b, Adjacent (upperVertices T) a b ∧ e.point.1∈Ioo a.1 b.1 := by
  have front := (front_unchanged cuts e.inner).mp e.facing
  rcases (upperHull_iff_graph_or_ray e.point).mp front with ⟨ed,mem,on⟩|ray
  · exact ⟨ed.l,ed.r,proper_edge (Finset.union_comm S T ▸ gp) dis.symm mem on e.front⟩
  · exact (ray.2.1 inner).elim

theorem IncidentEdges.hit {S T H} {e : EdgeEquality S T H} {p : Proposal}
    (inc : IncidentEdges e p) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k∈H,k.Local (upperClosure S) (upperClosure T)) : p.hit=some (p.row,e.point.1) := by
  have front := (front_unchanged cuts e.inner).mp e.facing
  have across := inc.between
  have inner : InnerSpan (UpperChain T) e.point.1 :=
    ⟨⟨_,mem_upperChain.mpr inc.opposing.1,across.1⟩,_,mem_upperChain.mpr inc.opposing.2.1,across.2⟩
  have graph : Graph (edges (UpperChain T)) e.point :=
    ((upperHull_iff_graph_or_ray e.point).mp front).resolve_right (fun ray => ray.2.1 inner)
  have first := e.height.trans (edge_roof e.edge ⟨e.column.1.le,e.column.2.le⟩)
  have second := ((graph_roof (upperChain_increasing T) e.point).mp graph).2.trans (edge_roof inc.opposing ⟨across.1.le,across.2.le⟩)
  apply p.hit_iff.mpr
  refine ⟨rfl,?_⟩
  change (e.point.1∈Ioo p.a.point.1 p.b.point.1 ∧ e.point.1∈Ioo p.c.point.1 p.d.point.1) ∧
    edgeHeight p.a.point p.b.point e.point.1=edgeHeight p.c.point p.d.point e.point.1 ∧
    edgeSlope p.a.point p.b.point≠edgeSlope p.c.point p.d.point
  rw [inc.left,inc.right]
  exact ⟨⟨e.column,across⟩,first.symm.trans second,crossing_slopes gp dis e.edge inc.opposing first second⟩

private theorem hits_occurrences {S T H} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k∈H,k.Local (upperClosure S) (upperClosure T)) {es : List (EdgeEquality S T H)} {ps}
    (refs : List.Forall₂ IncidentEdges es ps) :
    ((ps.filterMap Proposal.hit).map Prod.snd)=es.map (fun e => e.point.1) := by
  induction refs with
  | nil => rfl
  | cons head _ ih => simp [head.hit gp dis cuts,ih]

theorem rows_of_boundaries {S T H} {bands : List (SiteBand S T H)} {ps : List Proposal}
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k∈H,k.Local (upperClosure S) (upperClosure T))
    (refs : List.Forall₂ IncidentEdges (bands.flatMap SiteBand.handles) ps.reverse) :
    (produced ps).map Prod.snd=columns bands ∧ (produced ps).length=ps.length ∧ ps.length≤2*bands.length := by
  have match_ := hits_occurrences gp dis cuts refs
  have size := refs.length_eq
  simp only [List.length_reverse] at size
  have eq : (produced ps).map Prod.snd=columns bands := by simpa only [produced,List.filterMap_reverse,columns] using match_
  have card := congrArg List.length eq
  simp only [columns,List.length_map] at card
  have bound := band_volume bands
  simp only [columns,List.length_map] at bound
  exact ⟨eq,card.trans size,size ▸ bound⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference
