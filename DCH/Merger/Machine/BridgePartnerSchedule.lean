module

public import DCH.Merger.Machine.BridgePartnerUnique
public import DCH.Merger.Machine.BridgeSparse
public import DCH.Merger.TaggedDamage

/-! Determine the bridge searches after removal from changed tagged records
and from the old partner pointers of edges incident on the removed vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

def Assigned (I : Inputs) (z : Tagged) (e : Point×Point) :=
  Adjacent (upperVertices I.points) e.1 e.2 ∧ z.tag.InSpan e.1 e.2 z.point.1 ∧ Mixed I.left.toFinset I.right.toFinset e.1 e.2

def requests (I J : Inputs) (p : Point) :=
  (J.eventSet \ I.eventSet) ∪ (I.eventSet∩J.eventSet).filter fun z => ∃ e,Assigned I z e ∧ (e.1=p ∨ e.2=p)

theorem request_of_new_edge {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (dis : exclusive I) {z : Tagged} {e : Point×Point}
    (issued : z∈(I.replace d p L).eventSet) (new_ : Assigned (I.replace d p L) z e)
    (changed : ¬Adjacent (upperVertices I.points) e.1 e.2) : z∈requests I (I.replace d p L) p := by
  by_cases old : z∈I.eventSet
  · obtain ⟨a,prior,_⟩ := Tagged.unique_bridge gp dis (((eventSet_spec ok gp dis).1 z).mp old)
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨old,issued⟩,a,prior,?_⟩
    by_contra! both
    have eq := surviving_edge_same_partner legal.union_shrinks prior.1
      (retains_input (upperVertices_subset _ prior.1.1) both.1)
      (retains_input (upperVertices_subset _ prior.1.2.1) both.2) new_.1 z.tag prior.2.1 new_.2.1
    have same : e=a := eq
    exact changed (same ▸ prior.1)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨issued,old⟩)

theorem genuine_swap {S T : Finset Point} {z : Tagged} (gen : z.Genuine S T) : z.Genuine T S := by
  rcases gen with ⟨tag,one,two⟩|⟨d,tag,side⟩
  · exact .inl ⟨tag,two,one⟩
  · exact .inr ⟨d,tag,side.symm⟩

def Gap (S T : Finset Point) (e : Point×Point) :=
  ∃ a b : Point,BridgeEvent S T e.1 e.2 a b ∧ (∀ p∈S,p.1≤a.1) ∧ (∀ p∈T,b.1≤p.1) ∧ a.1<b.1

theorem scheduled_coverage {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (before : GeneralPosition I.points) (after : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) {e : Point×Point}
    (need : Needed I (I.replace d p L) post e) :
    let J := I.replace d p L
    (∃ z∈requests I J p,Assigned J z e) ∨ Gap J.left.toFinset J.right.toFinset e ∨ Gap J.right.toFinset J.left.toFinset e := by
  let J := I.replace d p L
  obtain ⟨local_,adj,absent⟩ := need
  have lv := Finset.mem_union.mp (upperVertices_subset _ adj.1)
  have rv := Finset.mem_union.mp (upperVertices_subset _ adj.2.1)
  have mix : Mixed J.left.toFinset J.right.toFinset e.1 e.2 := by
    by_cases inL : e.2∈J.left
    · have miss : e.1∉J.left := by simpa [chooseSide,J,Inputs.side,inL] using absent
      have first := lv.resolve_left (fun h => miss (List.mem_toFinset.mp h))
      exact .inr ⟨first,fun h => miss (List.mem_toFinset.mp h),List.mem_toFinset.mpr inL,Finset.disjoint_left.mp ex' (List.mem_toFinset.mpr inL)⟩
    · have miss : e.1∉J.right := by simpa [chooseSide,J,Inputs.side,inL] using absent
      have rr := rv.resolve_left (fun h => inL (List.mem_toFinset.mp h))
      exact .inl ⟨lv.resolve_right (fun h => miss (List.mem_toFinset.mp h)),fun h => miss (List.mem_toFinset.mp h),rr,fun h => inL (List.mem_toFinset.mp h)⟩
  have covered (z : Tagged) (g : z.Genuine J.left.toFinset J.right.toFinset) (span : z.tag.InSpan e.1 e.2 z.point.1) :
      ∃ z∈requests I J p,Assigned J z e := by
    have got : Assigned J z e := ⟨adj,span,mix⟩
    exact ⟨z,request_of_new_edge ok legal before ex (((eventSet_spec legal.result after ex').1 z).mpr g) got
      (window_edge_new legal gone cut adj local_),got⟩
  rcases mix with forward|rev
  · rcases tag_cover after ex' adj forward.1 forward.2.2.1 with ⟨z,g,s⟩|gap
    · exact .inl (covered z g s)
    · exact .inr (.inl gap)
  · have gp : GeneralPosition (J.right.toFinset∪J.left.toFinset : Finset Point) := by rw [Finset.union_comm];exact after
    have edge : Adjacent (upperVertices (J.right.toFinset∪J.left.toFinset : Finset Point)) e.1 e.2 := by rw [Finset.union_comm];exact adj
    rcases tag_cover gp ex'.symm edge rev.1 rev.2.2.1 with ⟨z,g,s⟩|gap
    · exact .inl (covered z (genuine_swap g) s)
    · exact .inr (.inr gap)

def finiteIncident (I : Inputs) (p : Point) (first : Bool) :=
  I.eventSet.filter fun z => z.tag=.finite ∧ ∃ e, Assigned I z e ∧ (if first then e.1 else e.2)=p

private theorem finiteGraphs {I : Inputs} {z : Tagged} (gen : z.Genuine I.left.toFinset I.right.toFinset)
    (fin : z.tag=.finite) : Graph (edges (UpperChain I.left.toFinset)) z.point ∧ Graph (edges (UpperChain I.right.toFinset)) z.point := by
  rcases gen with ⟨_,gs,gt⟩|⟨d,eq,_⟩
  · exact ⟨gs,gt⟩
  · cases d <;> simp_all

theorem finiteIncident_card {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) (p : Point) (first : Bool) :
    (finiteIncident I p first).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨issued,fx,e,ae,hit⟩ := Finset.mem_filter.mp hx
  obtain ⟨issued',fy,e',ae',hit'⟩ := Finset.mem_filter.mp hy
  have same : e=e' := by
    by_contra ne
    have order := edges_ordered upperVertex_x_injective ae.1 ae'.1 ne
    have a := ae.1.2.2.1
    have b := ae'.1.2.2.1
    cases first <;> simp at hit hit' <;> rcases order with bad|bad <;> simp only [hit,hit'] at a b bad <;> linarith
  subst e'
  have gs := finiteGraphs (((eventSet_spec ok gp ex).1 x).mp issued) fx
  have gt := finiteGraphs (((eventSet_spec ok gp ex).1 y).mp issued') fy
  have sx := ae.2.1
  have sy := ae'.2.1
  rw [fx] at sx
  rw [fy] at sy
  have points : x.point=y.point := by
    rcases ae.2.2 with forward|rev
    · exact finite_partner_unique gp ex ae.1 forward.1 forward.2.2.1 gs.1 gs.2 sx gt.1 gt.2 sy
    · have swap : GeneralPosition (I.right.toFinset∪I.left.toFinset : Finset Point) := by rw [Finset.union_comm];exact gp
      have adj : Adjacent (upperVertices (I.right.toFinset∪I.left.toFinset : Finset Point)) e.1 e.2 := by rw [Finset.union_comm];exact ae.1
      exact finite_partner_unique swap ex.symm adj rev.1 rev.2.2.1 gs.2 gs.1 sx gt.2 gt.1 sy
  cases x;cases y;simp_all

theorem requests_card {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (before : GeneralPosition I.points) (after : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) : (requests I (I.replace d p L) p).card ≤ 2*L.length+20 := by
  let J := I.replace d p L
  let finiteOut := finiteIncident I p true
  let finiteIn := finiteIncident I p false
  have sub : requests I J p ⊆ (J.eventSet \ I.eventSet) ∪ ((finiteOut∪finiteIn)∪I.sideSet) := by
    intro z hz
    rcases Finset.mem_union.mp hz with delta|selected
    · exact Finset.mem_union_left _ delta
    · obtain ⟨kept,e,assigned,endpoint_⟩ := Finset.mem_filter.mp selected
      have issued := (Finset.mem_inter.mp kept).1
      apply Finset.mem_union_right
      by_cases fin : z.tag=.finite
      · apply Finset.mem_union_left
        rcases endpoint_ with one|two
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨issued,fin,e,assigned,one⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨issued,fin,e,assigned,two⟩)
      · exact Finset.mem_union_right _ ((eventSet_spec ok before ex).2 z issued fin)
  have total := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have joins := Finset.card_union_le finiteOut finiteIn
  have ends := Finset.card_union_le (finiteOut∪finiteIn) I.sideSet
  have f₁ : finiteOut.card≤1 := finiteIncident_card ok before ex p true
  have f₂ : finiteIn.card≤1 := finiteIncident_card ok before ex p false
  have bound : (J.eventSet \ I.eventSet).card≤2*L.length+14 := (legal.tagged_damage ok before after ex ex').2
  have sides := sideSet_card I
  change (requests I J p).card≤_
  omega

end DCH.Merger.Physical.BridgeCode
