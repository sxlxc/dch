module

public import DCH.Merger.Machine.BridgeGapComplete

/-! A new equality above an unchanged public bridge can reuse the old
partner without executing FindBridge. Such a partner is among the old
retired event rows, the four old ray rows, and the original gap. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

private theorem finite_ne_side {S T : Finset Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    {l r q z : Point} {d : Bool} (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (ga : Graph (edges (UpperChain S)) q) (gb : Graph (edges (UpperChain T)) q) (qspan : q.1∈Ioo l.1 r.1)
    (side : SideAt (UpperChain S) (UpperChain T) d z) (span : (if d then EventTag.leftRay else .rightRay).InSpan l r z.1) : False := by
  have qA := (upperHull_iff_graph_or_ray _).mpr (.inl ga)
  have qB := (upperHull_iff_graph_or_ray _).mpr (.inl gb)
  obtain ⟨tip,at_,inner,low,rfl⟩ := side
  obtain ⟨v,ext⟩ := (endpoint_spec ..).mp at_
  have tv := upperVertices_subset _ v
  have above : tip∉upperClosure S := fun m => low.not_ge (closure_iff_roof.mp m).2
  have swap := Finset.union_comm S T ▸ gp
  obtain ⟨b,mem,on_⟩ := gb
  obtain ⟨ends,inside⟩ := proper_edge swap dis.symm mem on_ qA
  cases d with
  | true =>
    obtain ⟨x,mx,sx⟩ := inner.1
    obtain ⟨e,⟨adj,xl,xr,ls,_,rt,_⟩,_⟩ := left_end_crossing_bridge tv ext ⟨x,upperVertices_subset _ (mem_upperChain.mp mx),sx⟩ above
    have eq := event_edge_unique upperVertex_x_injective edge adj .leftRay span ⟨xl,xr⟩
    obtain ⟨el,er⟩ := Prod.mk.inj eq
    have after_ := (outer_crossing_side edge (el ▸ ls) (er ▸ rt) qspan qA qB).2 (subset_upperClosure _ tv) above ⟨span.1.le,span.2⟩
    exact after_.not_gt ((ext _ (upperVertices_subset _ ends.1)).trans_lt inside.1)
  | false =>
    obtain ⟨x,mx,sx⟩ := inner.2
    obtain ⟨e,⟨adj,xl,xr,lt_,_,rs,_⟩,_⟩ := right_end_crossing_bridge tv ext ⟨x,upperVertices_subset _ (mem_upperChain.mp mx),sx⟩ above
    have eq := event_edge_unique upperVertex_x_injective edge adj .rightRay span ⟨xl,xr⟩
    obtain ⟨el,er⟩ := Prod.mk.inj eq
    have rev : Adjacent (upperVertices (T∪S : Finset Point)) l r := Finset.union_comm S T ▸ edge
    have before := (outer_crossing_side rev (el ▸ lt_) (er ▸ rs) qspan qB qA).1 (subset_upperClosure _ tv) above ⟨span.1,span.2.le⟩
    exact before.not_gt (inside.2.trans_le (ext _ (upperVertices_subset _ ends.2.1)))

/-- A transverse equality's mixed edge cannot carry any additional tag,
including an end-ray event. -/
theorem finite_arc_unique {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (dis : exclusive I)
    {z u : Tagged} {e : Point×Point} (zmem : z∈I.eventSet) (umem : u∈I.eventSet)
    (fin : z.tag=.finite) (az : Assigned I z e) (au : Assigned I u e) : z=u := by
  have known := (eventSet_spec ok gp dis).1
  obtain ⟨gz,hz⟩ : Graph (edges (UpperChain I.left.toFinset)) z.point ∧ Graph (edges (UpperChain I.right.toFinset)) z.point := by
    rcases (known z).mp zmem with ⟨_,g,h⟩|⟨d,tag,_⟩
    · exact ⟨g,h⟩
    · cases d <;> simp_all
  have sp : z.point.1∈Ioo e.1.1 e.2.1 := by simpa only [fin,EventTag.InSpan] using az.2.1
  have rev : GeneralPosition (I.right.toFinset∪I.left.toFinset : Finset Point) := Finset.union_comm I.left.toFinset I.right.toFinset ▸ gp
  have back : Adjacent (upperVertices (I.right.toFinset∪I.left.toFinset : Finset Point)) e.1 e.2 := Finset.union_comm I.left.toFinset I.right.toFinset ▸ az.1
  rcases (known u).mp umem with ⟨tag,gu,hu⟩|⟨d,tag,side|side⟩
  · have us : u.point.1∈Ioo e.1.1 e.2.1 := by simpa only [tag,EventTag.InSpan] using au.2.1
    have eq : z.point=u.point := by
      rcases az.2.2 with f|v
      · exact finite_partner_unique gp dis az.1 f.1 f.2.2.1 gz hz sp gu hu us
      · exact finite_partner_unique rev dis.symm back v.1 v.2.2.1 hz gz sp hu gu us
    cases z;cases u;simp_all
  · exact (finite_ne_side gp dis az.1 gz hz sp side (tag ▸ au.2.1)).elim
  · exact (finite_ne_side rev dis.symm back hz gz sp side (tag ▸ au.2.1)).elim

def gapPartner (I : Inputs) (e : Point×Point) :=
  Adjacent (upperVertices I.points) e.1 e.2 ∧ Mixed I.left.toFinset I.right.toFinset e.1 e.2 ∧
    ∃ rev,Gap (I.side rev).toFinset (I.side (!rev)).toFinset e

theorem gap_partner_unique {I : Inputs} {a b : Point×Point} (ha : gapPartner I a) (hb : gapPartner I b) : a=b := by
  obtain ⟨rev,x,y,ev,max_,min_,split⟩ := ha.2.2
  obtain ⟨vx,vy⟩ := event_endpoints ev
  obtain ⟨z,_,only⟩ := separated_edge vx vy max_ min_ split
  have same (u : Point×Point) (h : gapPartner I u) : u=z := by
    have both : (u.1∈(I.side rev).toFinset ∧ u.2∈(I.side (!rev)).toFinset) ∨ (u.2∈(I.side rev).toFinset ∧ u.1∈(I.side (!rev)).toFinset) := by
      cases rev <;> rcases h.2.1 with f|v
      · exact .inl ⟨f.1,f.2.2.1⟩
      · exact .inr ⟨v.2.2.1,v.1⟩
      · exact .inr ⟨f.2.2.1,f.1⟩
      · exact .inl ⟨v.1,v.2.2.1⟩
    exact only u ⟨side_union I rev ▸ h.1,both.resolve_right (fun opp => h.1.2.2.1.not_gt ((max_ _ opp.1).trans_lt (split.trans_le (min_ _ opp.2))))⟩
  exact (same a ha).trans (same b hb).symm

def oldGap (I : Inputs) : Option (Point×Point) := if h : ∃ e,gapPartner I e then some h.choose else none

theorem oldGap_mem {I e} (m : gapPartner I e) : e∈oldGap I := by
  have ex : ∃ u,gapPartner I u := ⟨e,m⟩
  simpa only [oldGap,dite_eq_left ex,Option.mem_some_iff] using gap_partner_unique ex.choose_spec m

def remembered (I J : Inputs) := ((I.eventSet \ J.eventSet)∪I.sideSet).image (RequestQueue.partner I) ∪ (oldGap I).toList.toFinset

theorem remembered_bound {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) : (remembered I (I.replace d p L)).card≤17 := by
  let J := I.replace d p L
  let K := (I.eventSet \ J.eventSet)∪I.sideSet
  have lost := (legal.tagged_damage ok oldGP newGP dis newDis).1
  have rays := sideSet_card I
  have one : (oldGap I).toList.toFinset.card≤1 := by cases oldGap I <;> simp
  have images : (K.image (RequestQueue.partner I)).card≤K.card := Finset.card_image_le
  have few : K.card≤12+4 := (Finset.card_union_le ..).trans (Nat.add_le_add lost rays)
  change ((K.image (RequestQueue.partner I))∪(oldGap I).toList.toFinset).card≤17
  exact (Finset.card_union_le ..).trans (by omega)

theorem outside_edge {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (cut : I.visible=pre++p::post) (newDis : exclusive (I.replace d p L)) {z : Tagged} {e : Point×Point}
    (new_ : Assigned (I.replace d p L) z e) (inactive : ¬activeTag pre.getLast? post.head? z) :
    Adjacent (upperVertices I.points) e.1 e.2 ∧ Mixed I.left.toFinset I.right.toFinset e.1 e.2 := by
  let J := I.replace d p L
  have away := fun m => inactive ((activeTag_iff legal gone cut new_).mpr m)
  have current : J.visible=pre++I.report J++post := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  have member : e.2∈J.visible := mem_upperChain.mpr new_.1.2.1
  obtain ⟨a,b,c,k,old,now,same⟩ := outside_cuts (p:=p) (current ▸ member) away
  have adj := (prev_iff (cut.trans old)).mp (same.trans ((prev_iff (current.trans now)).mpr new_.1))
  have transfer (x : Point) (o : x∈upperVertices I.points) (j : x∈upperVertices J.points) (g : Bool) :
      x∈(J.side g).toFinset ↔ x∈(I.side g).toFinset := by
    simpa only [List.mem_toFinset] using retainedSide (p:=p) (upperVertices_subset _ o)
      (fun eq => gone ((congrArg (fun w => w∈J.points) eq).mp (upperVertices_subset _ j))) newDis g
  have el := transfer e.1 adj.1 new_.1.1
  have er := transfer e.2 adj.2.1 new_.1.2.1
  refine ⟨adj,?_⟩
  rcases new_.2.2 with h|h
  · exact .inl ⟨(el false).1 h.1,fun m => h.2.1 ((el true).2 m),(er true).1 h.2.2.1,fun m => h.2.2.2 ((er false).2 m)⟩
  · exact .inr ⟨(el true).1 h.1,fun m => h.2.1 ((el false).2 m),(er false).1 h.2.2.1,fun m => h.2.2.2 ((er true).2 m)⟩

theorem inactive_birth_remembered {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) {z : Tagged} {e : Point×Point}
    (born : z∈(I.replace d p L).eventSet \ I.eventSet) (new_ : Assigned (I.replace d p L) z e)
    (inactive : ¬activeTag pre.getLast? post.head? z) : e∈remembered I (I.replace d p L) := by
  let J := I.replace d p L
  obtain ⟨old,mix⟩ := outside_edge legal gone cut newDis new_ inactive
  have from_tag (u : Tagged) (g : u.Genuine I.left.toFinset I.right.toFinset) (span : u.tag.InSpan e.1 e.2 u.point.1) :
      e∈remembered I J := by
    have mem := ((eventSet_spec ok oldGP dis).1 u).mpr g
    have id := RequestQueue.partner_spec ok oldGP dis mem
    have eq := event_edge_unique upperVertex_x_injective id.1 old u.tag id.2.1 span
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨u,?_,eq⟩
    by_cases finite : u.tag=.finite
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
      intro still
      have also : Assigned J u e := ⟨new_.1,span,new_.2.2⟩
      have same := finite_arc_unique legal.result newGP newDis still (Finset.mem_sdiff.mp born).1 finite also new_
      exact (Finset.mem_sdiff.mp born).2 (same ▸ mem)
    · exact Finset.mem_union_right _ ((eventSet_spec ok oldGP dis).2 u mem finite)
  have from_gap (rev : Bool) (g : Gap (I.side rev).toFinset (I.side (!rev)).toFinset e) : e∈remembered I J :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (Option.mem_toList.mpr (oldGap_mem ⟨old,mix,rev,g⟩)))
  rcases mix with f|v
  · rcases tag_cover oldGP dis old f.1 f.2.2.1 with ⟨u,g,span⟩|gap
    · exact from_tag u g span
    · exact from_gap false gap
  · have rev : GeneralPosition (I.right.toFinset∪I.left.toFinset : Finset Point) := Finset.union_comm I.left.toFinset I.right.toFinset ▸ oldGP
    have back : Adjacent (upperVertices (I.right.toFinset∪I.left.toFinset : Finset Point)) e.1 e.2 := Finset.union_comm I.left.toFinset I.right.toFinset ▸ old
    rcases tag_cover rev dis.symm back v.1 v.2.2.1 with ⟨u,g,span⟩|gap
    · exact from_tag u (genuine_swap g) span
    · exact from_gap true gap

end DCH.Merger.Physical.BridgeCode
