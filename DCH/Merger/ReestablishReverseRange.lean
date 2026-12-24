module

public import DCH.Merger.ReestablishReverseOrigins
public import DCH.Merger.ReestablishPatch
import Mathlib.Tactic

/-! Localize the old opposite selections. Between the true packet
neighbors an old source vertex cannot survive as a post-edit input. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable V} {table : CandidateTable S}
local notation "End" => SiteEnd V S K
local notation "Old" => SiteEnd S V G

theorem HeldSites.record_range {a b : End} (s : HeldSites tab a b) (c : End) (mem : c∈s.ends) : c.point.1∈Icc a.point.1 b.point.1 := by
  induction s with
  | done p => obtain rfl := Finset.mem_singleton.mp mem; exact ⟨le_rfl,le_rfl⟩
  | @step p m r cell tail ih =>
    rcases Finset.mem_insert.mp mem with eq|inTail
    · subst c; exact ⟨le_rfl,cell.order.1.le.trans tail.order⟩
    · obtain ⟨lo,hi⟩ := ih inTail
      exact ⟨cell.order.1.le.trans lo,hi⟩

namespace Historical

theorem Sites.reverse_range {p q : Old} (s : Sites table p q) (prior : Opposite (K:=K) tab s.bands) {z : End} (m : z∈prior.ends) : z.point.1∈Icc p.point.1 q.point.1 := by
  induction s with
  | done => cases prior; cases m
  | @step p mid last cell tail ih =>
    have before := cell.width.le
    cases cell with
    | forward => cases prior with | forward _ _ prior => exact ⟨before.trans (ih prior m).1,(ih prior m).2⟩
    | reverse e f _ _ =>
      cases prior with | reverse _ _ a b x y cells prior =>
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨(congrArg Prod.fst x).symm.le,(congrArg Prod.fst x).trans_le (before.trans tail.order)⟩
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨before.trans_eq (congrArg Prod.fst y).symm,(congrArg Prod.fst y).trans_le tail.order⟩
      rcases Finset.mem_union.mp m with here|later
      · have loc := cells.record_range z here
        exact ⟨(congrArg Prod.fst x).symm.trans_le loc.1,loc.2.trans ((congrArg Prod.fst y).trans_le tail.order)⟩
      · exact ⟨before.trans (ih prior later).1,(ih prior later).2⟩

theorem SpliceView.Valid.past_absent {v : SpliceView} (edit : v.Valid V T) : v.old∉T := by
  let A := v.prefixPart++v.leftEnd.toList
  let B := v.rightEnd.toList++v.suffixPart
  have ordered : (A++v.old::B).Pairwise (fun i j : Point => i.1<j.1) := by simpa [A,B,SpliceView.oldList,List.append_assoc] using edit.before.increasing
  have before : v.old∉A := fun mem => ((List.pairwise_append.mp ordered).2.2 v.old mem v.old List.mem_cons_self).false
  have after : v.old∉B := fun mem => ((List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 _ mem).false
  have fresh : v.old∉v.fresh := fun mem => edit.freshInputs _ mem (upperVertices_subset _ edit.old_vertex)
  intro mem
  have live : v.old∈A++v.fresh++B := by simpa only [A,B,SpliceView.newList,List.append_assoc] using (edit.after.inputs _).mpr mem
  simp only [List.mem_append,before,after,fresh,or_self] at live

theorem SpliceView.Valid.old_middle_absent {v : SpliceView} (edit : v.Valid V T) {l r z : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (vert : z∈upperVertices V) (inside : z.1∈Ioo l.1 r.1) : z∉T := by
  have eq : z.1=v.old.1 := le_antisymm (le_of_not_gt (fun later => inside.2.not_ge (edit.right_target_covers right vert later)))
    (le_of_not_gt (fun before => inside.1.not_ge (edit.left_target_covers left vert before)))
  exact (upperVertex_x_injective vert edit.old_vertex eq) ▸ SpliceView.Valid.past_absent edit

end Historical
end DCH.Merger
