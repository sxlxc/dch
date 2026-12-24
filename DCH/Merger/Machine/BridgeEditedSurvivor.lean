module

public import DCH.Merger.Machine.BridgeEditedArc

/-! The other saved arcs on the edited chain, whose old contact survives.
A public pivot cannot lie between that contact and its saved source.
The whole strict arc therefore stays beyond one of the splice guards. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable
open scoped Classical

private theorem old_gap {S V : Finset Point} {src dst q : Point} (arc : SurvivingArc S V src dst)
    (visible : q∈upperVertices (S∪V : Finset Point)) : q.1∉Ioo (min src.1 dst.1) (max src.1 dst.1) := by
  rintro within
  rcases arc.bridge with edge|edge
  · have span := (uIcc_of_ge edge.2.2.1.le) ▸ arc.between
    rw [min_eq_right span.1,max_eq_left span.1] at within
    exact (within.2.trans_le span.2).not_ge (edge.2.2.2 q visible within.1)
  · have span := (uIcc_of_le edge.2.2.1.le) ▸ arc.between
    rw [min_eq_left span.2,max_eq_right span.2] at within
    exact within.2.not_ge (edge.2.2.2 q visible (span.1.trans_lt within.1))

private theorem outside_arc {S V T : Finset Point} {v : SpliceView} (h : v.Valid V S) {src dst : Point}
    (arc : SurvivingArc V T src dst) (visible : v.old∈upperVertices (V∪T : Finset Point))
    (live : src≠v.old) (survived : dst≠v.old) :
    ∀ x∈Ioo (min src.1 dst.1) (max src.1 dst.1),v.Outside x := by
  have pivot : v.old∈upperVertices V := (h.before.vertices _).mp (by simp [SpliceView.oldList])
  have ns : src.1≠v.old.1 := fun eq => live (upperVertex_x_injective arc.source pivot eq)
  have nd : dst.1≠v.old.1 := fun eq => survived (upperVertex_x_injective arc.own_tip pivot eq)
  have outside := old_gap arc visible
  have sides : (src.1<v.old.1 ∧ dst.1<v.old.1) ∨ (v.old.1<src.1 ∧ v.old.1<dst.1) := by
    rcases lt_or_gt_of_ne ns with l|r <;> rcases lt_or_gt_of_ne nd with a|b
    · exact .inl ⟨l,a⟩
    · exact (outside ⟨(min_le_left _ _).trans_lt l,b.trans_le (le_max_right _ _)⟩).elim
    · exact (outside ⟨(min_le_right _ _).trans_lt a,r.trans_le (le_max_left _ _)⟩).elim
    · exact .inr ⟨r,b⟩
  intro x m
  rcases sides with ⟨s,d⟩|⟨s,d⟩
  · cases hl : v.leftEnd with
    | none => exact (s.not_ge (h.absent_left_target hl src arc.source)).elim
    | some l => exact .inl ⟨l,hl,m.2.trans_le (max_le (h.left_target_covers hl arc.source s) (h.left_target_covers hl arc.own_tip d))⟩
  · cases hr : v.rightEnd with
    | none => exact (s.not_ge (h.absent_right_target hr src arc.source)).elim
    | some r => exact .inr ⟨r,hr,(le_min (h.right_target_covers hr arc.source s) (h.right_target_covers hr arc.own_tip d)).trans_lt m.1⟩

/-- A saved pair for an old bridge whose edited-side contact survived
has the protection used by either native search orientation. -/
theorem EditedArc.survived {S V T : Finset Point} {v : SpliceView} (h : v.Valid V S)
    (shrink : upperClosure S⊆upperClosure V) (pivot : v.old∈upperVertices (V∪T : Finset Point))
    {src dst : Point} (arc : SurvivingArc V T src dst) (live : src≠v.old) (survived : dst≠v.old) :
    EditedArc S T src dst := by
  have keep := h.keeps_input arc.target survived
  have visible := upperVertex_persists (upperClosure_union_mono shrink (Subset.rfl : upperClosure T⊆upperClosure T)) arc.old_tip (Finset.mem_union_left T keep)
  have outside := outside_arc h arc pivot live survived
  refine ⟨new_vertex h (h.keeps_input (upperVertices_subset _ arc.source) live),new_vertex h keep,?_,?_,
    fun _ _ _ edge _ past => surviving_left_barrier edge visible past,
    fun _ _ _ edge _ past => surviving_right_barrier edge visible past⟩
  · intro q within col
    exact arc.avoid (T:=T) Subset.rfl q ⟨old_front h (outside _ col) within.1,within.2⟩ col
  · intro q input new_ col
    have links : ∃ n : Neighbors,n.point=q ∧ n.Valid V ∧ n.Valid S := by
      rcases outside _ col with ⟨g,guard_,first⟩|⟨g,guard_,last⟩
      · exact h.before_left_target guard_ input first
      · exact h.after_right_target guard_ input last
    obtain ⟨n,eq,prior,now⟩ := links
    have old := (unchanged_neighbors_visibility prior now (B:=T)).mpr (eq ▸ new_)
    exact old_gap arc (eq ▸ old) col

end DCH.Merger.Physical.BridgeCode
