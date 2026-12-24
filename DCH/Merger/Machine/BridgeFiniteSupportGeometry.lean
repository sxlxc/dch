module

public import DCH.Merger.Machine.BridgeFiniteSupportWindow

/-! A surviving finite event determines two strict source edges on the new
chains. The witnesses describe the cells located by the two directed walks. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice RayScan Overlay CertificateDifference CertificateEventDelta
open scoped Classical

theorem source_edge {e : Edge} {xs : List Cell} (m : e∈Sweep.model xs) :
    ∃a b,Sweep.SourceEdge xs a b ∧ a.point=e.l ∧ b.point=e.r := by
  induction xs with
  | nil => cases m
  | cons a as ih =>
    rw [Sweep.model_cons] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨a,_,⟨[],as,rfl,rfl⟩,rfl,rfl⟩
    · obtain ⟨l,r,edge,p,q⟩ := ih m
      exact ⟨l,r,edge.cons a,p,q⟩

theorem target {J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (dis : exclusive J)
    (xs : Bool→List Cell) (pts : ∀g,(xs g).map Cell.point=UpperChain (J.side g).toFinset)
    {z : Tagged} (seen : z∈J.eventSet) (finite : z.tag=.finite) (id : ℕ) :
    ∃q : FiniteQueue.Ticket,q.id=id ∧ q.tagged=z ∧ q.x=z.point.1 ∧ q.proposal.edges.Meets q.x ∧
      Sweep.SourcePair (xs false) (xs true) q.proposal := by
  obtain ⟨ga,gb⟩ := (finite_member ok gp dis true finite).mp seen
  obtain ⟨a,ma,xa⟩ := ga
  obtain ⟨b,mb,xb⟩ := gb
  have ga' : z.point∈upperHull J.left.toFinset := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨a,ma,xa⟩)
  have gb' : z.point∈upperHull J.right.toFinset := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨b,mb,xb⟩)
  obtain ⟨aa,ax⟩ := proper_edge gp dis ma xa gb'
  obtain ⟨bb,bx⟩ := proper_edge (Finset.union_comm J.left.toFinset J.right.toFinset ▸ gp) dis.symm mb xb ga'
  obtain ⟨u,v,edge,up,vp⟩ := source_edge (xs:=xs false) (e:=a) (by simpa only [Sweep.model,pts,Bool.not_true] using ma)
  obtain ⟨w,c,edge',wp,cp⟩ := source_edge (xs:=xs true) (e:=b) (by simpa only [Sweep.model,pts] using mb)
  let p : Proposal := ⟨id,u,v,w,c⟩
  let q : FiniteQueue.Ticket := ⟨p,z.point.1⟩
  refine ⟨q,rfl,?_,rfl,?_,edge,edge'⟩
  · change finiteTag (z.point.1,edgeHeight u.point v.point z.point.1)=z
    rw [up,vp,←xa.2]
    cases z; simp_all only [finiteTag,Prod.mk.eta]
  · change (z.point.1∈Set.Ioo u.point.1 v.point.1 ∧ z.point.1∈Set.Ioo w.point.1 c.point.1) ∧
      edgeHeight u.point v.point z.point.1=edgeHeight w.point c.point z.point.1 ∧ edgeSlope u.point v.point≠edgeSlope w.point c.point
    rw [up,vp,wp,cp]
    exact ⟨⟨ax,bx⟩,xa.2.symm.trans xb.2,crossing_slopes gp dis aa bb xa.2 xb.2⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
