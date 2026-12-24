module

public import DCH.Merger.Machine.BridgeFiniteSurvivor

/-! The two old certificates may have been looked up independently at the
left and right endpoints. Each supplies the opposite shell in its first
field. The old represented hull determines both directed search starts. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference Set
open scoped Classical

private theorem archived_cuts {S T : Finset Point} {as bs : List Cell} {l r q : Point} {a b : Cell}
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T)
    (ga : Graph (edges (UpperChain S)) q) (gb : Graph (edges (UpperChain T)) q)
    (span : q.1∈Ioo l.1 r.1) (incoming outgoing : Point)
    (inc : BridgeEvent S T l r a.point incoming) (out : BridgeEvent S T l r outgoing b.point)
    (left : as.map Cell.point=UpperChain S) (right : bs.map Cell.point=UpperChain T)
    (ma : a∈as) (mb : b∈bs) :
    ∃u v,CrossingCut true as q.1 a u ∧ CrossingCut false bs q.1 b v := by
  obtain ⟨u,_,au,_,ux,_,_,_⟩ := archive_edges gp dis edge ls rt ga gb span inc
  obtain ⟨_,v,_,vb,_,vx,_,_⟩ := archive_edges gp dis edge ls rt ga gb span out
  obtain ⟨a',u',ap,at_,acut,ax,ue⟩ := source_cut left au
  obtain ⟨v',b',bp,bt,bcut,ve,bx⟩ := source_cut right vb
  have one {A : Finset Point} {xs : List Cell} (h : xs.map Cell.point=UpperChain A) : (xs.map Cell.point).Nodup := by
    rw [h];exact (upperChain_increasing A).imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  have aok : a'=a := List.inj_on_of_nodup_map (one left) (by simp [acut]) ma ax
  have bok : b'=b := List.inj_on_of_nodup_map (one right) (by simp [bcut]) mb bx
  subst a';subst b'
  refine ⟨u',v',⟨⟨ap,at_,acut⟩,ux.1,?_⟩,⟨⟨bt.reverse,bp.reverse,?_⟩,vx.2,?_⟩⟩
  · change q.1<u'.point.1;rw [ue];exact ux.2
  · simp [oriented,bcut,List.append_assoc]
  · change v'.point.1<q.1;rw [ve];exact vx.1

def firstSide (d g : Bool) := if g then d else !d

theorem from_rooms {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (dis : exclusive I)
    (xs orig : Bool→List Cell) (d g : Bool) (unchanged : xs (!d)=orig (!d))
    (pts : ∀s,(orig s).map Cell.point=UpperChain (I.side s).toFinset)
    {z : Tagged} (seen : z∈I.eventSet) (finite : z.tag=.finite) {l r : Point}
    (assigned : Assigned I z (l,r)) (a b : Cell) (inc out : Point)
    (left : l∈(I.side (firstSide d g)).toFinset) (right : r∈(I.side (!(firstSide d g))).toFinset)
    (a_ : a∈orig (firstSide d g)) (b_ : b∈orig (!(firstSide d g)))
    (incoming : BridgeEvent (I.side (firstSide d g)).toFinset (I.side (!(firstSide d g))).toFinset l r a.point inc)
    (outgoing : BridgeEvent (I.side (firstSide d g)).toFinset (I.side (!(firstSide d g))).toFinset l r out b.point) :
    Nonempty (Resident xs (orig d) d g z.point.1 a b) := by
  let i := firstSide d g
  have union_ : (I.side i).toFinset ∪ (I.side (!i)).toFinset=I.points := side_union I i
  have ex : Disjoint (I.side i).toFinset (I.side (!i)).toFinset := by cases i <;> first | exact dis | exact dis.symm
  obtain ⟨gb,ga⟩ := (CertificateEventDelta.finite_member ok gp dis i finite).mp seen
  have span : z.point.1∈Ioo l.1 r.1 := by simpa only [finite,EventTag.InSpan] using assigned.2.1
  obtain ⟨u,v,ac,bc⟩ := archived_cuts (union_ ▸ gp) ex (union_ ▸ assigned.1) left right ga gb span inc out incoming outgoing (pts i) (pts (!i)) a_ b_
  cases g
  · change CrossingCut true (orig (!d)) z.point.1 a u at ac
    have other : CrossingCut false (orig d) z.point.1 b v := by simpa [i,firstSide] using bc
    exact ⟨⟨v,u,other,unchanged ▸ ac⟩⟩
  · change CrossingCut true (orig d) z.point.1 a u at ac
    exact ⟨⟨u,v,ac,unchanged ▸ bc⟩⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
