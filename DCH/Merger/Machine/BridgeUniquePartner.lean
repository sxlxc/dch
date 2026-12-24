module

public import DCH.Merger.Machine.BridgeRetarget

/-! Every non-gap mixed bridge has at most one tagged equality. The
half-open ray conventions keep the two possible events at a singleton
on their respective incoming and outgoing edges. An unchanged edge
above a new equality therefore belongs to a retired old equality or
to the original gap. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

private theorem tip_owners {S T : Finset Point} {d : Bool} {l r q : Point}
    (side : SideAt (UpperChain S) (UpperChain T) d q) (adj : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (span : (if d then EventTag.leftRay else .rightRay).InSpan l r q.1) :
    if d then l∈S ∧ r∈T else l∈T ∧ r∈S := by
  obtain ⟨tip,ed,inner,low,rfl⟩ := side
  obtain ⟨v,ext⟩ := (endpoint_spec ..).mp ed
  have input := upperVertices_subset _ v
  have above : tip∉upperClosure S := fun m => low.not_ge (closure_iff_roof.mp m).2
  cases d with
  | true =>
    obtain ⟨x,m,less⟩ := inner.1
    obtain ⟨e,⟨edge,bl,br,ls,_,rt,_⟩,_⟩ := left_end_crossing_bridge input ext ⟨x,upperVertices_subset _ (mem_upperChain.mp m),less⟩ above
    obtain ⟨ll,rr⟩ := Prod.mk.inj (event_edge_unique upperVertex_x_injective adj edge .leftRay span ⟨bl,br⟩)
    exact ⟨ll ▸ ls,rr ▸ rt⟩
  | false =>
    obtain ⟨x,m,less⟩ := inner.2
    obtain ⟨e,⟨edge,bl,br,lt_,_,rs,_⟩,_⟩ := right_end_crossing_bridge input ext ⟨x,upperVertices_subset _ (mem_upperChain.mp m),less⟩ above
    obtain ⟨ll,rr⟩ := Prod.mk.inj (event_edge_unique upperVertex_x_injective adj edge .rightRay span ⟨bl,br⟩)
    exact ⟨ll ▸ lt_,rr ▸ rs⟩

private theorem known_ray {S T : Finset Point} {l r : Point} {z : Tagged} (dis : Disjoint S T)
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S)
    (g : z.Genuine S T) (non : z.tag≠.finite) (span : z.tag.InSpan l r z.point.1) :
    sideHit (UpperChain S) (UpperChain T) true=some z ∨ sideHit (UpperChain T) (UpperChain S) false=some z := by
  have back := Finset.union_comm S T ▸ edge
  rcases g with ⟨fin,_⟩|⟨d,tag,side|side⟩
  · exact (non fin).elim
  · have own := tip_owners side edge (tag ▸ span)
    cases d
    · exact (Finset.disjoint_left.mp dis ls own.1).elim
    · exact .inl (sideHit_spec.mpr ⟨tag,side⟩)
  · have own := tip_owners side back (tag ▸ span)
    cases d
    · exact .inr (sideHit_spec.mpr ⟨tag,side⟩)
    · exact (Finset.disjoint_left.mp dis ls own.1).elim

private theorem opposite_rays {S T : Finset Point} {l r : Point} {u v : Tagged}
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T)
    (early : sideHit (UpperChain S) (UpperChain T) true=some u) (us : u.tag.InSpan l r u.point.1)
    (late : sideHit (UpperChain T) (UpperChain S) false=some v) (vs : v.tag.InSpan l r v.point.1) : False := by
  obtain ⟨left_,p⟩ := sideHit_spec.mp early
  obtain ⟨right_,q⟩ := sideHit_spec.mp late
  have on_ := q.contact
  obtain ⟨x,xend,inner,low,ux⟩ := p
  obtain ⟨y,yend,_,_,vy⟩ := q
  obtain ⟨xv,_⟩ := (endpoint_spec ..).mp xend
  have last := ((endpoint_spec ..).mp yend).2
  obtain ⟨t,mt,xt⟩ := inner.2
  have xy : x.1<y.1 := xt.trans_le (last _ (upperVertices_subset _ (mem_upperChain.mp mt)))
  have ux' : u.point.1=x.1 := by rw [ux]
  have vy' : v.point.1=y.1 := by rw [vy]
  rw [left_,ux'] at us
  rw [right_,vy'] at vs
  have qspan : v.point.1∈Ioo l.1 r.1 := vy' ▸ (show y.1∈Ioo l.1 r.1 from ⟨us.1.trans xy,vs.2⟩)
  have out : x∉upperClosure S := fun h => low.not_ge (closure_iff_roof.mp h).2
  have later := (outer_crossing_side edge ls rt qspan on_.2 on_.1).2
    (subset_upperClosure _ (upperVertices_subset _ xv)) out ⟨us.1.le,us.2⟩
  exact xy.not_ge (vy' ▸ later)

theorem arc_unique_tag {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (dis : exclusive I)
    {z u : Tagged} {e : Point×Point} (zmem : z∈I.eventSet) (umem : u∈I.eventSet)
    (az : Assigned I z e) (au : Assigned I u e) : z=u := by
  by_cases zf : z.tag=.finite
  · exact finite_arc_unique ok gp dis zmem umem zf az au
  by_cases uf : u.tag=.finite
  · exact (finite_arc_unique ok gp dis umem zmem uf au az).symm
  have rays {S T : Finset Point} (uv : Disjoint S T) (edge : Adjacent (upperVertices (S∪T : Finset Point)) e.1 e.2)
      (ls : e.1∈S) (rt : e.2∈T) (gz : z.Genuine S T) (gu : u.Genuine S T) : z=u := by
    rcases known_ray uv edge ls gz zf az.2.1 with left_|right_ <;> rcases known_ray uv edge ls gu uf au.2.1 with left'|right'
    · exact Option.some.inj (left_.symm.trans left')
    · exact (opposite_rays edge ls rt left_ az.2.1 right' au.2.1).elim
    · exact (opposite_rays edge ls rt left' au.2.1 right_ az.2.1).elim
    · exact Option.some.inj (right_.symm.trans right')
  have issued := (eventSet_spec ok gp dis).1
  rcases az.2.2 with f|v
  · exact rays dis az.1 f.1 f.2.2.1 ((issued z).mp zmem) ((issued u).mp umem)
  · exact rays dis.symm (Finset.union_comm I.left.toFinset I.right.toFinset ▸ az.1) v.1 v.2.2.1
      (genuine_swap ((issued z).mp zmem)) (genuine_swap ((issued u).mp umem))

def retiredArcs (I J : Inputs) := (I.eventSet \ J.eventSet).image (RequestQueue.partner I) ∪ (oldGap I).toList.toFinset

theorem inactive_birth_retired {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) {z : Tagged}
    (born : z∈(I.replace d p L).eventSet \ I.eventSet) (inactive : ¬activeTag pre.getLast? post.head? z) :
    RequestQueue.partner (I.replace d p L) z∈retiredArcs I (I.replace d p L) := by
  let J := I.replace d p L
  let e := RequestQueue.partner J z
  have new_ := RequestQueue.partner_spec legal.result newGP newDis (Finset.mem_sdiff.mp born).1
  have oldPool := inactive_birth_remembered ok legal gone cut oldGP newGP dis newDis born new_ inactive
  rcases Finset.mem_union.mp oldPool with id|gap
  · obtain ⟨u,mu,eq⟩ := Finset.mem_image.mp id
    have issued : u∈I.eventSet := (Finset.mem_union.mp mu).elim (fun h => (Finset.mem_sdiff.mp h).1) (fun h =>
      ((eventSet_spec ok oldGP dis).1 u).mpr (by
        obtain ⟨dir,tag,side⟩ := sideEvents_spec.mp (List.mem_toFinset.mp h)
        exact .inr ⟨dir,tag,by simpa only [←ok.1,←ok.2] using side⟩))
    have old := RequestQueue.partner_spec ok oldGP dis issued
    have span : u.tag.InSpan e.1 e.2 u.point.1 := by rw [show e=RequestQueue.partner I u from eq.symm];exact old.2.1
    have retired : u∉J.eventSet := by
      intro kept
      have identical := arc_unique_tag legal.result newGP newDis kept (Finset.mem_sdiff.mp born).1
        (show Assigned J u e from ⟨new_.1,span,new_.2.2⟩) new_
      exact (Finset.mem_sdiff.mp born).2 (identical ▸ issued)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,Finset.mem_sdiff.mpr ⟨issued,retired⟩,eq⟩)
  · exact Finset.mem_union_right _ gap

theorem retired_bound {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) : (retiredArcs I (I.replace d p L)).card≤13 := by
  let J := I.replace d p L
  have bound := (legal.tagged_damage ok oldGP newGP dis newDis).1
  have one : (oldGap I).toList.toFinset.card≤1 := by cases oldGap I <;> simp
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans bound) one)

theorem old_gap_excludes_events {I : Inputs} {d p L} (legal : LegalReplace I d p L)
    (newGP : GeneralPosition (I.replace d p L).points) (newDis : exclusive (I.replace d p L))
    {e : Point×Point} (gap : gapPartner I e) : (I.replace d p L).eventSet=∅ := by
  let J := I.replace d p L
  obtain ⟨rev,x,y,_,last,first,apart⟩ := gap.2.2
  have smaller (g : Bool) : upperClosure (J.side g).toFinset⊆upperClosure (I.side g).toFinset := by
    by_cases same : g=d
    · exact same ▸ legal.shrinking
    · have flip : g=(!d) := by cases g <;> cases d <;> simp_all
      rw [flip,show J.side (!d)=I.side (!d) from fixedSide ..]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z seen
  have eq := (events_cover newGP newDis z.point).mp ⟨z,((eventSet_spec legal.result newGP newDis).1 z).mp seen,rfl⟩
  have old (g : Bool) : z.point∈upperClosure (I.side g).toFinset := by
    apply smaller g
    have on_ : z.point∈upperHull (J.side g).toFinset := by cases g;exact eq.1;exact eq.2
    exact (isClosed_upperClosure (J.side g).toFinset).closure_eq ▸ on_.1
  obtain ⟨a,ma,high⟩ := (closure_iff_roof.mp (old rev)).1.2
  obtain ⟨b,mb,low⟩ := (closure_iff_roof.mp (old (!rev))).1.1
  exact apart.not_ge ((first _ (upperVertices_subset _ (mem_upperChain.mp mb))).trans (low.trans (high.trans (last _ (upperVertices_subset _ (mem_upperChain.mp ma))))))

/-- The certificate's actual retired event rows contain the new
partner. No remembered ray table or original gap lookup is required. -/
theorem retired_owner {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L)) {z : Tagged}
    (born : z∈(I.replace d p L).eventSet \ I.eventSet) (inactive : ¬activeTag pre.getLast? post.head? z) :
    ∃ u∈I.eventSet \ (I.replace d p L).eventSet,RequestQueue.partner I u=RequestQueue.partner (I.replace d p L) z := by
  have old := inactive_birth_retired ok legal gone cut oldGP newGP dis newDis born inactive
  rcases Finset.mem_union.mp old with hit|horizontal
  · exact Finset.mem_image.mp hit
  · by_cases ex : ∃ e,gapPartner I e
    · have none_ := old_gap_excludes_events legal newGP newDis ex.choose_spec
      exact (Finset.notMem_empty _ (none_ ▸ (Finset.mem_sdiff.mp born).1)).elim
    · simp [oldGap,ex] at horizontal

end DCH.Merger.Physical.BridgeCode
