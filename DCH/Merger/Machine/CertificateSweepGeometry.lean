module

public import DCH.Merger.Machine.CertificateSweep

/-! The native sweep visits the complete set of finite crossings in
strict order, including updates whose source starts or ends inside the
other source. No interior guard or certificate band is required. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference.Sweep
open PointerMachine FingerTree.Code SourceSplice Overlay Set CertificateEventDelta
open scoped Classical

private theorem visited_mem (A B : List Edge) (q : Edge×Edge) (m : q∈Overlay.sweep A B) : q.1∈A ∧ q.2∈B := by
  cases A with
  | nil => simp [Overlay.sweep] at m
  | cons a as =>
    cases B with
    | nil => simp [Overlay.sweep] at m
    | cons b bs =>
      rw [Overlay.sweep] at m
      rcases List.mem_cons.mp m with rfl|later
      · exact ⟨List.mem_cons_self,List.mem_cons_self⟩
      · split at later
        · exact (visited_mem _ _ _ later).imp_left (List.mem_cons_of_mem a)
        · exact (visited_mem _ _ _ later).imp_right (List.mem_cons_of_mem b)
termination_by A.length+B.length
decreasing_by all_goals subst_vars; simp

def before (p q : Edge×Edge) := min p.1.r.1 p.2.r.1≤max q.1.l.1 q.2.l.1

private theorem between_edges {a b : Edge} (h : a.Before b) : a.r.1≤b.l.1 := h.elim LT.lt.le (fun eq => (congrArg Prod.fst eq).le)

theorem visit_order (A B : List Edge) (left : A.Pairwise Edge.Before) (right : B.Pairwise Edge.Before) :
    (Overlay.sweep A B).Pairwise before := by
  cases A with
  | nil => simp [Overlay.sweep]
  | cons a as =>
    cases B with
    | nil => simp [Overlay.sweep]
    | cons b bs =>
      by_cases earlier : a.r.1≤b.r.1
      · rw [Overlay.sweep,ite_eq_left earlier,List.pairwise_cons]
        refine ⟨?_,visit_order _ _ (List.pairwise_cons.mp left).2 right⟩
        intro q m
        have gap := between_edges ((List.pairwise_cons.mp left).1 _ (visited_mem _ _ q m).1)
        exact (min_le_left ..).trans (gap.trans (le_max_left ..))
      · rw [Overlay.sweep,ite_eq_right earlier,List.pairwise_cons]
        refine ⟨?_,visit_order _ _ left (List.pairwise_cons.mp right).2⟩
        intro q m
        have gap := between_edges ((List.pairwise_cons.mp right).1 _ (visited_mem _ _ q m).2)
        exact (min_le_right ..).trans (gap.trans (le_max_right ..))
termination_by A.length+B.length
decreasing_by all_goals subst_vars; simp

theorem history_order {ps : List Proposal} {A B : List Edge} (left : A.Pairwise Edge.Before) (right : B.Pairwise Edge.Before)
    (order : ps.map info=(Overlay.sweep A B).reverse) : ps.Pairwise (fun a b => b.before a) := by
  have h := (visit_order A B left right).reverse
  rw [←order] at h
  exact List.pairwise_map.mp h

/-- A reported homogeneous column is exactly a genuine finite event
on the two upper chains. This also covers empty and singleton sources. -/
theorem all_crossings {S T : Finset Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    {ps : List Proposal} (path : ps.map info=(Overlay.sweep (edges (UpperChain S)) (edges (UpperChain T))).reverse) (x : ℝ) :
    (∃ p∈ps,p.edges.Meets x) ↔ Graph (edges (UpperChain S)) (x,roof (UpperChain S) x) ∧
      Graph (edges (UpperChain T)) (x,roof (UpperChain S) x) := by
  let A := edges (UpperChain S)
  let B := edges (UpperChain T)
  have ao := Overlay.edges_ordered (upperChain_increasing S)
  have bo_ := Overlay.edges_ordered (upperChain_increasing T)
  have path_ (p : Proposal) (m : p∈ps) : info p∈Overlay.sweep A B :=
    List.mem_reverse.mp (path ▸ List.mem_map_of_mem (f:=info) m)
  constructor
  · rintro ⟨p,m,span,h,_⟩
    have inLists := visited_mem A B _ (path_ p m)
    let pt : Point := (x,edgeHeight p.edges.a p.edges.b x)
    have a : Graph A pt := ⟨_,inLists.1,⟨span.1.1.le,span.1.2.le⟩,rfl⟩
    have b : Graph B pt := ⟨_,inLists.2,⟨span.2.1.le,span.2.2.le⟩,h⟩
    have eq : pt=(x,roof (UpperChain S) x) := Prod.ext rfl (((graph_roof (upperChain_increasing S) pt).mp a).2)
    exact eq ▸ ⟨a,b⟩
  · intro both
    let pt : Point := (x,roof (UpperChain S) x)
    obtain ⟨pair,m,left,right⟩ := (sweep_spec A B ao.2 bo_.2 ao.1 bo_.1 pt).mpr both
    have member : pair∈ps.map info := path ▸ List.mem_reverse.mpr m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
    have inLists := visited_mem A B _ m
    have sl : pt∈upperHull S := (upperHull_iff_graph_or_ray pt).mpr (.inl both.1)
    have sr : pt∈upperHull T := (upperHull_iff_graph_or_ray pt).mpr (.inl both.2)
    obtain ⟨aa,ax⟩ := proper_edge gp dis inLists.1 left sr
    obtain ⟨bb,bx⟩ := proper_edge (Finset.union_comm S T ▸ gp) dis.symm inLists.2 right sl
    exact ⟨p,hp,⟨ax,bx⟩,left.2.symm.trans right.2,crossing_slopes gp dis aa bb left.2 right.2⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference.Sweep
