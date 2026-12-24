module

public import DCH.Merger.Machine.ReplaceInitialPairs
public import DCH.Merger.Machine.BridgeStoredFaces

/-! A directed ray that keeps the same equality point on a shrinking
source keeps the facing end of its supporting edge. Its other end
may change. Both ray directions use the same support argument. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open Set CertificateEventDelta
open scoped Classical


def rayContact (S : Finset Point) (tip : Point) (left : Bool) : Tagged :=
  ⟨(tip.1,roof (UpperChain S) tip.1),if left then .leftRay else .rightRay⟩

theorem ray_contact {S T : Finset Point} {a b tip : Point} {left}
    (edge : Adjacent (upperVertices S) a b) (inside : tip.1∈Ioo a.1 b.1)
    (end_ : tip∈upperVertices T) (above : tip∉upperClosure S) (ext : ExtremeX T left tip) :
    (rayContact S tip left).Genuine S T := by
  have inner : InnerSpan (UpperChain S) tip.1 :=
    ⟨⟨a,mem_upperChain.mpr edge.1,inside.1⟩,b,mem_upperChain.mpr edge.2.1,inside.2⟩
  have span : Spans (UpperChain S) tip.1 :=
    ⟨⟨a,mem_upperChain.mpr edge.1,inside.1.le⟩,b,mem_upperChain.mpr edge.2.1,inside.2.le⟩
  have low : roof (UpperChain S) tip.1<tip.2 := lt_of_not_ge (fun ge => above (closure_iff_roof.mpr ⟨span,ge⟩))
  exact .inr ⟨left,rfl,.inl ⟨tip,(endpoint_spec ..).mpr ⟨end_,ext⟩,inner,low,rfl⟩⟩

theorem kept_extreme {S T : Finset Point} {tip left}
    (shrink : upperClosure T⊆upperClosure S) (ext : ExtremeX S left tip) : ExtremeX T left tip := by
  intro q m
  obtain ⟨⟨a,ma,ax⟩,b,mb,bx⟩ := (closure_iff_roof.mp (shrink (subset_upperClosure _ m))).1
  cases left
  · exact bx.trans (ext b (upperVertices_subset _ (mem_upperChain.mp mb)))
  · exact (show tip.1≤a.1 from ext a (upperVertices_subset _ (mem_upperChain.mp ma))).trans ax

theorem kept_ray_faces {S A B : Finset Point} {a b tip : Point} {left}
    (shrink : upperClosure A⊆upperClosure S)
    (gp : GeneralPosition (A∪B : Finset Point)) (ex : Disjoint A B)
    (edge : Adjacent (upperVertices S) a b) (inside : tip.1∈Ioo a.1 b.1)
    (tipNow : tip∈B) (issued : (rayContact S tip left).Genuine A B) :
    ∃x y,Adjacent (upperVertices A) x y ∧ tip.1∈Ioo x.1 y.1 ∧ (a∈A → a=x) ∧ (b∈A → b=y) := by
  let q := (rayContact S tip left).point
  have both : q∈upperHull A ∧ q∈upperHull B := (events_cover gp ex q).mp ⟨_,issued,rfl⟩
  have apart (x) (m : x∈UpperChain A) : x.1≠q.1 := by
    have mx := upperVertices_subset _ (mem_upperChain.mp m)
    exact fun eq => Finset.disjoint_left.mp ex mx
      (gp.columns (Finset.mem_union_left B mx) (Finset.mem_union_right A tipNow) eq ▸ tipNow)
  have graph : Graph (edges (UpperChain A)) q := by
    rcases (upperHull_iff_graph_or_ray q).mp both.1 with g|⟨⟨⟨x,mx,lo⟩,y,my,hi⟩,notInner,_⟩
    · exact g
    exact (notInner ⟨⟨x,mx,lo.lt_of_ne (apart _ mx)⟩,y,my,hi.lt_of_ne (apart _ my).symm⟩).elim
  obtain ⟨e,me,on_⟩ := graph
  obtain ⟨adj,span⟩ := proper_edge gp ex me on_ both.2
  have height : q.2=edgeHeight a b q.1 := by
    have before := (graph_roof (upperChain_increasing S) _).mp
      (edge_graph (q:=(tip.1,edgeHeight a b tip.1)) edge inside rfl)
    exact before.2.symm
  exact ⟨e.l,e.r,adj,span,common_faces shrink (gp.mono Finset.subset_union_left).triples
    edge adj inside span (height.symm.trans on_.2)⟩

end DCH.Merger.Physical.PaperReplace
