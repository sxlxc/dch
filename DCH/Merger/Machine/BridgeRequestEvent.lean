module

public import DCH.Merger.Machine.BridgeRequestFilter

/-! A tag in the edit queue supplies the actual two facing sources for
the bridge search, including coincident left- and right-ray records. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

def FacingEvent (S T : Finset Point) (l r : Point) :=
  l∈S ∧ r∈T ∧ ∃ a b : Point,BridgeEvent S T l r a b

private theorem side_facing {S T : Finset Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    {d : Bool} {q l r : Point} (side : SideAt (UpperChain S) (UpperChain T) d q)
    (adj : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (span : (if d then EventTag.leftRay else .rightRay).InSpan l r q.1) : FacingEvent S T l r ∨ FacingEvent T S l r := by
  have other := side.contact.2
  obtain ⟨tip,ext,inner,low,rfl⟩ := side
  obtain ⟨v,bound⟩ := (endpoint_spec ..).mp ext
  obtain ⟨⟨lp,ml,ll⟩,rp,mr,rr⟩ := inner
  obtain ⟨a,ma,on_⟩ := (graph_roof (upperChain_increasing S) (tip.1,roof (UpperChain S) tip.1)).mpr
    ⟨⟨⟨lp,ml,ll.le⟩,rp,mr,rr.le⟩,rfl⟩
  obtain ⟨edge,inside⟩ := proper_edge gp dis ma on_ other
  have above : tip∉upperClosure S := fun mem => low.not_ge (closure_iff_roof.mp mem).2
  cases d with
  | true =>
    obtain ⟨e,⟨real_,before,after,first,_,last,_⟩,_⟩ := left_end_crossing_bridge (upperVertices_subset _ v) bound
      ⟨a.l,upperVertices_subset _ edge.1,inside.1⟩ above
    have eq := event_edge_unique upperVertex_x_injective adj real_ .leftRay span ⟨before,after⟩
    obtain ⟨eqL,eqR⟩ := Prod.mk.inj eq
    exact .inl ⟨eqL ▸ first,eqR ▸ last,a.l,tip,.leftRay a.r edge inside v above bound span⟩
  | false =>
    obtain ⟨e,⟨real_,before,after,first,_,last,_⟩,_⟩ := right_end_crossing_bridge (upperVertices_subset _ v) bound
      ⟨a.r,upperVertices_subset _ edge.2.1,inside.2⟩ above
    have eq := event_edge_unique upperVertex_x_injective adj real_ .rightRay span ⟨before,after⟩
    obtain ⟨eqL,eqR⟩ := Prod.mk.inj eq
    exact .inr ⟨eqL ▸ first,eqR ▸ last,tip,a.r,.rightRay a.l edge inside v above bound span⟩

private theorem finite_facing {S T : Finset Point} {a b : Edge} {q l r : Point}
    (aa : Adjacent (upperVertices S) a.l a.r) (bb : Adjacent (upperVertices T) b.l b.r)
    (ax : q.1∈Ioo a.l.1 a.r.1) (bx : q.1∈Ioo b.l.1 b.r.1)
    (ay : q.2=edgeHeight a.l a.r q.1) (by_ : q.2=edgeHeight b.l b.r q.1)
    (slope : edgeSlope a.l a.r<edgeSlope b.l b.r)
    (adj : Adjacent (upperVertices (S∪T : Finset Point)) l r) (span : q.1∈Ioo l.1 r.1) : FacingEvent S T l r := by
  obtain ⟨x,y,edge,xs,yt,xa,by',_,_⟩ := transverse_sources aa bb ax bx ay by_ slope
  have eq := event_edge_unique upperVertex_x_injective adj edge .finite span ⟨xa.trans_lt ax.1,bx.2.trans_le by'⟩
  obtain ⟨ll,rr⟩ := Prod.mk.inj eq
  exact ⟨ll ▸ xs,rr ▸ yt,a.l,b.r,.transverse a.r b.l q aa bb ax bx ay by_ slope span⟩

theorem assigned_facing {S T : Finset Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    {z : Tagged} {l r : Point} (g : z.Genuine S T) (adj : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (span : z.tag.InSpan l r z.point.1) : FacingEvent S T l r ∨ FacingEvent T S l r := by
  have rev : GeneralPosition (T∪S : Finset Point) := by rwa [Finset.union_comm]
  have swapped : Adjacent (upperVertices (T∪S : Finset Point)) l r := by rwa [Finset.union_comm]
  rcases g with ⟨tag,⟨a,ma,xa⟩,b,mb,xb⟩|⟨d,tag,side|side⟩
  · obtain ⟨aa,ax⟩ := proper_edge gp dis ma xa ((upperHull_iff_graph_or_ray _).mpr (.inl ⟨b,mb,xb⟩))
    obtain ⟨bb,bx⟩ := proper_edge rev dis.symm mb xb ((upperHull_iff_graph_or_ray _).mpr (.inl ⟨a,ma,xa⟩))
    rw [tag] at span
    rcases lt_or_gt_of_ne (crossing_slopes gp dis aa bb xa.2 xb.2) with less|more
    · exact .inl (finite_facing aa bb ax bx xa.2 xb.2 less adj span)
    · exact .inr (finite_facing bb aa bx ax xb.2 xa.2 more swapped span)
  · exact side_facing gp dis side adj (tag ▸ span)
  · exact (side_facing rev dis.symm side swapped (tag ▸ span)).symm

/-- Different scheduled transverse records give distinct runs indexed by final edge. -/
theorem finite_search_injective {J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J)
    (Z : Finset Tagged) (issued : Z⊆J.eventSet) (edge : Tagged→Point×Point) (assigned : ∀ z∈Z,Assigned J z (edge z)) :
    InjOn edge (Z.filter fun z => z.tag=.finite) := by
  intro z mz u mu eq
  obtain ⟨hm,hf⟩ := Finset.mem_filter.mp mz
  obtain ⟨hn,hg⟩ := Finset.mem_filter.mp mu
  apply Finset.card_le_one.mp (finiteIncident_card ok gp ex (edge z).1 true)
  · exact Finset.mem_filter.mpr ⟨issued hm,hf,edge z,assigned z hm,rfl⟩
  · exact Finset.mem_filter.mpr ⟨issued hn,hg,edge u,assigned u hn,congrArg Prod.fst eq.symm⟩

/-- Repeated partner edges on the four side rays are charged without
requiring the queue to deduplicate them by output. -/
theorem ray_search_budget {J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J)
    (Z : Finset Tagged) (issued : Z⊆J.eventSet) (run : Tagged→ExecutedSearch) :
    let rays := Z.filter (fun z => z.tag≠.finite)
    let V := rays.biUnion (fun z => (run z).departed.toFinset)
    ∑z∈rays,searchCost (run z).departed.length ≤ rays.card*searchCost 0+V.card*4*(iteration.cost+2) := by
  let rays := Z.filter (fun z => z.tag≠.finite)
  let V := rays.biUnion (fun z => (run z).departed.toFinset)
  have c : rays.card≤4 := (Finset.card_le_card (show rays⊆J.sideSet from
    fun z h => (eventSet_spec ok gp ex).2 z (issued (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2)).trans (sideSet_card J)
  have one (z) (h : z∈rays) : searchCost (run z).departed.length≤searchCost 0+V.card*(iteration.cost+2) := by
    have sub : (run z).departed.toFinset⊆V := Finset.subset_biUnion_of_mem (fun t => (run t).departed.toFinset) h
    have s := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (run z).departed_nodup] at s
    rw [searchCost_affine]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ s) _
  have h := Finset.sum_le_sum one
  simp only [Finset.sum_const,smul_eq_mul] at h
  change _≤rays.card*searchCost 0+V.card*4*(iteration.cost+2)
  calc
    _ ≤ _ := h
    _ = rays.card*searchCost 0+V.card*rays.card*(iteration.cost+2) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ c)) _

end DCH.Merger.Physical.BridgeCode
