module

public import DCH.Merger.Machine.BridgeRetiredLookup

/-! With disjoint horizontal domains the union has a single mixed edge
and no genuine equality. If this gap is new on a surviving bridge, a
retired equality owns that same bridge. If the old domains were already
disjoint, both old facing endpoints of the surviving bridge persist. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

theorem gap_no_events {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (dis : exclusive I)
    {e : Point×Point} (gap : gapPartner I e) : I.eventSet=∅ := by
  obtain ⟨rev,a,b,_,last,first,split⟩ := gap.2.2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z m
  have pair := (events_cover gp dis z.point).mp ⟨z,((eventSet_spec ok gp dis).1 z).mp m,rfl⟩
  have roof (g : Bool) : z.point∈upperClosure (I.side g).toFinset := by
    have on_ : z.point∈upperHull (I.side g).toFinset := by cases g;exact pair.1;exact pair.2
    exact (isClosed_upperClosure (I.side g).toFinset).closure_eq ▸ on_.1
  obtain ⟨l,ml,hi⟩ := (closure_iff_roof.mp (roof rev)).1.2
  obtain ⟨r,mr,lo⟩ := (closure_iff_roof.mp (roof (!rev))).1.1
  exact split.not_ge ((first _ (upperVertices_subset _ (mem_upperChain.mp mr))).trans (lo.trans (hi.trans (last _ (upperVertices_subset _ (mem_upperChain.mp ml))))))

theorem gap_retired_owner {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) {e : Point×Point} {z : Tagged}
    (gap : gapPartner (I.replace d p L) e) (assigned : Assigned (I.replace d p L) z e)
    (inactive : ¬activeTag pre.getLast? post.head? z) (oldEvents : I.eventSet.Nonempty) :
    ∃ u∈I.eventSet \ (I.replace d p L).eventSet,RequestQueue.partner I u=e := by
  let J := I.replace d p L
  have empty : J.eventSet=∅ := gap_no_events legal.result newGP newDis gap
  obtain ⟨old,mix⟩ := outside_edge legal gone cut newDis assigned inactive
  have record (u : Tagged) (g : u.Genuine I.left.toFinset I.right.toFinset) (in_ : u.tag.InSpan e.1 e.2 u.point.1) :
      ∃ u∈I.eventSet \ J.eventSet,RequestQueue.partner I u=e := by
    have mem := ((eventSet_spec ok oldGP dis).1 u).mpr g
    have known := RequestQueue.partner_spec ok oldGP dis mem
    exact ⟨u,by simpa only [empty,Finset.sdiff_empty] using mem,event_edge_unique upperVertex_x_injective known.1 old u.tag known.2.1 in_⟩
  have impossible (i : Bool) (h : Gap (I.side i).toFinset (I.side (!i)).toFinset e) : False :=
    oldEvents.ne_empty (gap_no_events ok oldGP dis ⟨old,mix,i,h⟩)
  rcases mix with f|r
  · rcases tag_cover oldGP dis old f.1 f.2.2.1 with ⟨u,g,span⟩|h
    · exact record u g span
    · exact (impossible false h).elim
  · rcases tag_cover ((Finset.union_comm I.left.toFinset I.right.toFinset).symm ▸ oldGP) dis.symm
      ((Finset.union_comm I.left.toFinset I.right.toFinset).symm ▸ old) r.1 r.2.2.1 with ⟨u,g,span⟩|h
    · exact record u (genuine_swap g) span
    · exact (impossible true h).elim

theorem gap_old_or_event {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (dis : exclusive I) {e : Point×Point}
    (edge : Adjacent (upperVertices I.points) e.1 e.2) (mixed : Mixed I.left.toFinset I.right.toFinset e.1 e.2)
    (none_ : I.eventSet=∅) : gapPartner I e := by
  have absent (u : Tagged) (g : u.Genuine I.left.toFinset I.right.toFinset) : False := by
    have m := ((eventSet_spec ok gp dis).1 u).mpr g
    simp only [none_,Finset.notMem_empty] at m
  refine ⟨edge,mixed,?_⟩
  rcases mixed with f|r
  · rcases tag_cover gp dis edge f.1 f.2.2.1 with ⟨u,g,_⟩|h
    · exact (absent u g).elim
    · exact ⟨false,h⟩
  · rcases tag_cover ((Finset.union_comm I.left.toFinset I.right.toFinset).symm ▸ gp) dis.symm
      ((Finset.union_comm I.left.toFinset I.right.toFinset).symm ▸ edge) r.1 r.2.2.1 with ⟨u,g,_⟩|h
    · exact (absent u (genuine_swap g)).elim
    · exact ⟨true,h⟩

theorem old_edge_away {I : Inputs} {d p L} (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    {e : Point×Point} (old : Adjacent (upperVertices I.points) e.1 e.2) (now : Adjacent (upperVertices (I.replace d p L).points) e.1 e.2)
    {a : Point} (span : a.1∈Icc e.1.1 e.2.1) : a≠p := by
  rintro rfl
  have eq : a=e.1 ∨ a=e.2 := by
    by_cases left : e.1.1=a.1
    · exact .inl (upperVertex_x_injective (mem_upperChain.mp legal.exposed) old.1 left.symm)
    by_cases right : a.1=e.2.1
    · exact .inr (upperVertex_x_injective (mem_upperChain.mp legal.exposed) old.2.1 right)
    exact ((span.2.lt_of_ne right).not_ge (old.2.2.2 a (mem_upperChain.mp legal.exposed) (span.1.lt_of_ne left))).elim
  have keep (v : Point) (h : a=v) (m : v∈(I.replace d a L).points) : a∈(I.replace d a L).points := (congrArg (fun q => q∈(I.replace d a L).points) h).mpr m
  exact gone (eq.elim (fun h => keep _ h (upperVertices_subset _ now.1)) (fun h => keep _ h (upperVertices_subset _ now.2.1)))

theorem old_gap_faces {I : Inputs} {d p L} (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (dis : exclusive (I.replace d p L)) {e : Point×Point} (rev : Bool) {a b : Point}
    (edge : Adjacent (upperVertices I.points) e.1 e.2) (now : Adjacent (upperVertices (I.replace d p L).points) e.1 e.2)
    (ls : e.1∈(I.side rev).toFinset) (rt : e.2∈(I.side (!rev)).toFinset)
    (av : a∈upperVertices (I.side rev).toFinset) (bv : b∈upperVertices (I.side (!rev)).toFinset)
    (last : ∀ x∈(I.side rev).toFinset,x.1≤a.1) (first : ∀ x∈(I.side (!rev)).toFinset,b.1≤x.1)
    (split : a.1<b.1) :
    BridgeEvent ((I.replace d p L).side rev).toFinset ((I.replace d p L).side (!rev)).toFinset e.1 e.2 a b := by
  let J := I.replace d p L
  have shrink (g : Bool) : upperClosure (J.side g).toFinset⊆upperClosure (I.side g).toFinset := by
    by_cases edit : g=d
    · exact edit ▸ legal.shrinking
    · have flip : g=(!d) := by cases g <;> cases d <;> simp_all
      rw [flip,show J.side (!d)=I.side (!d) from fixedSide ..]
  have stays (g : Bool) (c : Point) (v : c∈upperVertices (I.side g).toFinset) (span : c.1∈Icc e.1.1 e.2.1) : c∈upperVertices (J.side g).toFinset := by
    have own := upperVertices_subset _ v
    have m : c∈I.points := side_union I g ▸ Finset.mem_union_left (I.side (!g)).toFinset own
    have held := ((retainedSide m (old_edge_away legal gone edge now span) dis g).2 (List.mem_toFinset.mp own))
    exact upperVertex_persists (shrink g) v (List.mem_toFinset.mpr held)
  refine .gap (stays rev a av ⟨last _ ls,split.le.trans (first _ rt)⟩) (stays (!rev) b bv ⟨(last _ ls).trans split.le,first _ rt⟩) split ?_ ?_
  · intro q m
    obtain ⟨v,mem,above⟩ := (closure_iff_roof.mp (shrink rev (subset_upperClosure _ m))).1.2
    exact above.trans (last _ (upperVertices_subset _ (mem_upperChain.mp mem)))
  · intro q m
    obtain ⟨v,mem,below⟩ := (closure_iff_roof.mp (shrink (!rev) (subset_upperClosure _ m))).1.1
    exact (first _ (upperVertices_subset _ (mem_upperChain.mp mem))).trans below

theorem BridgeEvent.of_separated {S T : Finset Point} {l r a b : Point} (event : BridgeEvent S T l r a b)
    (split : ∀ x∈S,∀ y∈T,x.1<y.1) :
    a∈upperVertices S ∧ b∈upperVertices T ∧ a.1<b.1 ∧ (∀ x∈S,x.1≤a.1) ∧ (∀ y∈T,b.1≤y.1) := by
  cases event with
  | transverse u v q au vb ax bx _ _ _ _ =>
    exact ((split u (upperVertices_subset _ au.2.1) v (upperVertices_subset _ vb.1)).not_ge (bx.1.trans ax.2).le).elim
  | leftRay u au inside bv _ _ _ =>
    exact ((split u (upperVertices_subset _ au.2.1) b (upperVertices_subset _ bv)).not_ge inside.2.le).elim
  | rightRay v vb inside av _ _ _ =>
    exact ((split a (upperVertices_subset _ av) v (upperVertices_subset _ vb.1)).not_ge inside.1.le).elim
  | gap av bv ab last first => exact ⟨av,bv,ab,last,first⟩

theorem separated_faces_persist {I : Inputs} {d p L} (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (dis : exclusive (I.replace d p L)) {e : Point×Point} (g : Bool) {a b : Point}
    (edge : Adjacent (upperVertices I.points) e.1 e.2) (now : Adjacent (upperVertices (I.replace d p L).points) e.1 e.2)
    (ls : e.1∈(I.side g).toFinset) (rt : e.2∈(I.side (!g)).toFinset)
    (event : BridgeEvent (I.side g).toFinset (I.side (!g)).toFinset e.1 e.2 a b)
    (split : ∀ x∈(I.side g).toFinset,∀ y∈(I.side (!g)).toFinset,x.1<y.1) :
    BridgeEvent ((I.replace d p L).side g).toFinset ((I.replace d p L).side (!g)).toFinset e.1 e.2 a b := by
  obtain ⟨av,bv,apart,last,first⟩ := BridgeEvent.of_separated event split
  exact old_gap_faces legal gone dis g edge now ls rt av bv last first apart

end DCH.Merger.Physical.BridgeCode
