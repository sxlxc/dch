module

public import DCH.Merger.Machine.BridgePartnerSchedule
public import DCH.Merger.Machine.BridgeSave

/-! Two guard comparisons select exactly the requested tags whose
bridge actually changes the local public links. They use the event column
and the old guards; the output partner need not be found first. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

def afterGuard (z : Tagged) (g : Point) := g.1<z.point.1 ∨ (g.1=z.point.1 ∧ z.tag=.rightRay)

def activeTag (left right : Option Point) (z : Tagged) :=
  (∀ g∈left,afterGuard z g) ∧ (∀ g∈right,¬afterGuard z g)

theorem afterGuard_iff {S : Finset Point} {l r g : Point} {z : Tagged}
    (edge : Adjacent (upperVertices S) l r) (visible : g∈upperVertices S) (span : z.tag.InSpan l r z.point.1) :
    afterGuard z g ↔ g.1<r.1 := by
  have two := edge.2.2.2 g visible
  unfold afterGuard
  cases tag : z.tag <;> rw [tag] at span <;> simp only [EventTag.InSpan,mem_Ioo] at span <;> simp <;> grind

theorem window_columns {J : Inputs} {pre fresh post : List Point} (order : J.visible=pre++fresh++post) {r : Point}
    (member : r∈J.visible) : r∈fresh++post.head?.toList ↔
    (∀ g∈pre.getLast?,g.1<r.1) ∧ (∀ g∈post.head?,r.1≤g.1) := by
  have ord := upperChain_increasing J.points
  change J.visible.Pairwise _ at ord
  rw [order] at ord member
  obtain ⟨early,_,bound⟩ := List.pairwise_append.mp ord
  obtain ⟨left,_,mid⟩ := List.pairwise_append.mp early
  constructor
  · rintro hit
    rcases List.mem_append.mp hit with inF|inR
    · exact ⟨fun g hg => mid g (List.mem_of_mem_getLast? hg) r inF,
        fun g hg => (bound r (List.mem_append_right _ inF) g (List.mem_of_mem_head? hg)).le⟩
    · have hr : post.head?=some r := Option.mem_toList.mp inR
      exact ⟨fun g hg => bound g (List.mem_append_left _ (List.mem_of_mem_getLast? hg)) r (List.mem_of_head? hr),
        fun g hg => (Option.some.inj (hr.symm.trans hg)) ▸ le_rfl⟩
  · rintro ⟨low,high⟩
    rcases List.mem_append.mp member with bef|aft
    · rcases List.mem_append.mp bef with first|mid_
      · have ne := List.ne_nil_of_mem first
        have last := List.getLast?_eq_some_getLast ne
        have weak := left.imp (fun h => le_of_lt h)
        exact ((low _ last).not_ge (weak.rel_getLast_of_rel_getLast_getLast first le_rfl)).elim
      · exact List.mem_append_left _ mid_
    · cases post with
      | nil => contradiction
      | cons a rest =>
        have le_ := high a rfl
        rcases List.mem_cons.mp aft with same|later
        · simp [same]
        · have ordered := (List.pairwise_append.mp ord).2.1
          exact (le_.not_gt ((List.pairwise_cons.mp ordered).1 r later)).elim

theorem activeTag_iff {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    {z : Tagged} {e : Point×Point} (addr : Assigned (I.replace d p L) z e) :
    activeTag pre.getLast? post.head? z ↔ e.2∈editedEnds I (I.replace d p L) post := by
  let J := I.replace d p L
  have shape : J.visible=pre++I.report J++post := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  have left {g} (hg : g∈pre.getLast?) : g∈upperVertices J.points := mem_upperChain.mp (show g∈J.visible by rw [shape];exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hg)))
  have right {g} (hg : g∈post.head?) : g∈upperVertices J.points := mem_upperChain.mp (show g∈J.visible by rw [shape];exact List.mem_append_right _ (List.mem_of_mem_head? hg))
  rw [show editedEnds I J post=I.report J++post.head?.toList from rfl,window_columns shape (mem_upperChain.mpr addr.1.2.1)]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun g h => (afterGuard_iff addr.1 (left h) addr.2.1).mp (a g h),
      fun g h => le_of_not_gt (fun lt => b g h ((afterGuard_iff addr.1 (right h) addr.2.1).mpr lt))⟩
  · rintro ⟨a,b⟩
    exact ⟨fun g h => (afterGuard_iff addr.1 (left h) addr.2.1).mpr (a g h),
      fun g h test => (b g h).not_gt ((afterGuard_iff addr.1 (right h) addr.2.1).mp test)⟩

end DCH.Merger.Physical.BridgeCode
