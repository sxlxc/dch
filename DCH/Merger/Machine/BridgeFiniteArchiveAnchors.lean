module

public import DCH.Merger.Machine.BridgeFiniteSupportGeometry

/-! A finite event in the span of an occupied pair of contact rooms
determines the adjacent edge to each archived facing shell. This recovers
which side of the column each shell lies on from the old represented hull. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference Set
open scoped Classical

theorem archive_edges {S T : Finset Point} {l r a b q : Point}
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T)
    (ga : Graph (edges (UpperChain S)) q) (gb : Graph (edges (UpperChain T)) q)
    (span : q.1∈Ioo l.1 r.1) (ev : BridgeEvent S T l r a b) :
    ∃u v,Adjacent (upperVertices S) a u ∧ Adjacent (upperVertices T) v b ∧
      q.1∈Ioo a.1 u.1 ∧ q.1∈Ioo v.1 b.1 ∧ q.2=edgeHeight a u q.1 ∧ q.2=edgeHeight v b q.1 := by
  have front : q∈upperHull S := (upperHull_iff_graph_or_ray q).mpr (.inl ga)
  have back : q∈upperHull T := (upperHull_iff_graph_or_ray q).mpr (.inl gb)
  obtain ⟨a0,ma,xa⟩ := ga
  obtain ⟨b0,mb,xb⟩ := gb
  have ga' : Graph (edges (UpperChain S)) q := ⟨_,ma,xa⟩
  have gb' : Graph (edges (UpperChain T)) q := ⟨_,mb,xb⟩
  obtain ⟨ab,ax⟩ := proper_edge gp dis ma xa back
  obtain ⟨cd,bx⟩ := proper_edge (Finset.union_comm S T ▸ gp) dis.symm mb xb front
  cases ev with
  | transverse u v pt ab cd x y s t _ stay =>
    have eq := finite_partner_unique gp dis edge ls rt (edge_graph ab x s) (edge_graph cd y t) stay ga' gb' span
    exact eq ▸ ⟨u,v,ab,cd,x,y,s,t⟩
  | leftRay u au inside bv above small stay =>
    have early := (outer_crossing_side edge ls rt span front back).2
      (subset_upperClosure _ (upperVertices_subset _ bv)) above ⟨stay.1.le,stay.2⟩
    exact (early.not_gt ((small _ (upperVertices_subset _ cd.1)).trans_lt bx.1)).elim
  | rightRay v vb inside av above large stay =>
    have late := (outer_crossing_side edge ls rt span front back).1
      (subset_upperClosure _ (upperVertices_subset _ av)) above ⟨stay.1,stay.2.le⟩
    exact (late.not_gt (ax.2.trans_le (large _ (upperVertices_subset _ ab.2.1)))).elim
  | gap av bv sep large small =>
    have upper := ax.2.trans_le (large _ (upperVertices_subset _ ab.2.1))
    have lower := (small _ (upperVertices_subset _ cd.1)).trans_lt bx.1
    exact (upper.asymm (sep.trans lower)).elim

theorem source_cut {S : Finset Point} {xs : List Cell} (points : xs.map Cell.point=UpperChain S)
    {a b : Point} (ed : Adjacent (upperVertices S) a b) :
    ∃u v pre post,xs=pre++u::v::post ∧ u.point=a ∧ v.point=b := by
  obtain ⟨as,bs,cut⟩ := adjacent_cut ed
  have list_ : xs.map Cell.point=as++a::b::bs := points.trans cut
  obtain ⟨pre,tail,form,_,rest⟩ := List.map_eq_append_iff.mp list_
  cases tail with
  | nil => simp at rest
  | cons u uv =>
    cases uv with
    | nil => simp at rest
    | cons v post =>
      have h := List.cons.inj rest
      exact ⟨u,v,pre,post,form,h.1,(List.cons.inj h.2).1⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
