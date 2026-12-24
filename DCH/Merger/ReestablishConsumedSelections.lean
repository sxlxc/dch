module

public import DCH.Merger.ReestablishReverseRange
public import DCH.Merger.MixedSlab
import Mathlib.Tactic

/-! An old selected source vertex in the consumed reverse archive lies in
an open negative streak. Guard selection places every such vertex strictly
between the two packet neighbors, so it is absent after replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "C" => PointCertificate V S K

theorem Sites.selected_reverseAt {p q : Old} (s : Sites table p q) (prior : Opposite (K:=K) tab s.bands) {c : C} (m : .selected c∈prior.ends) : s.reverseAt c.origin.1 := by
  induction s with
  | done => cases prior; cases m
  | @step p mid last cell tail ih =>
    cases cell with
    | forward => cases prior with | forward _ _ other => exact ih other m
    | reverse e f _ _ =>
      cases prior with | reverse _ _ u z ux zx cells other =>
      rcases Finset.mem_insert.mp m with d|m
      · cases d
      rcases Finset.mem_insert.mp m with d|m
      · cases d
      rcases Finset.mem_union.mp m with inCell|inTail
      · obtain ⟨lo,hi⟩ := cells.record_range (.selected c) inCell
        have l : u.point.1<c.origin.1 := lt_of_le_of_ne lo (u.no_vertex c.rays.vertex).symm
        have r : c.origin.1<z.point.1 := lt_of_le_of_ne hi (z.no_vertex c.rays.vertex)
        exact .inl ⟨(congrArg Prod.fst ux).symm.trans_lt l,r.trans_eq (congrArg Prod.fst zx)⟩
      · exact .inr (ih other inTail)

theorem Sites.Local.consumed_selection {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (lp : Choice false all.certs all.equalities l.1 v.old.1 p) (rq : Choice true all.certs all.equalities r.1 v.old.1 q)
    (core : Opposite (K:=K) tab s.live.bands) (c : C) (record : .selected c∈core.ends) :
    c.origin.1∈Ioo l.1 r.1 ∧ c.origin∉T := by
  have ⟨slab,neg⟩ := s.live.old_reverse (s.live.selected_reverseAt core record)
  have wings := Sites.choice_wings s left right lp rq
  have lo : l.1<c.origin.1 := by
    rcases lt_trichotomy l.1 c.origin.1 with yes|eq|less
    · exact yes
    · cases lp with
      | outside _ sign => exact (neg.not_ge (eq ▸ sign)).elim
      | inside _ _ inside _ => exact (inside.1.not_ge (slab.1.le.trans_eq eq.symm)).elim
    · exact (neg.not_ge (wings _ slab (.inl ⟨l,left,less⟩))).elim
  have hi : c.origin.1<r.1 := by
    rcases lt_trichotomy c.origin.1 r.1 with yes|eq|less
    · exact yes
    · cases rq with
      | outside _ sign => exact (neg.not_ge (eq.symm ▸ sign)).elim
      | inside _ _ inside _ => exact ((neg_lt_neg_iff.mp inside.1).not_ge (eq.symm.trans_le slab.2.le)).elim
    · exact (neg.not_ge (wings _ slab (.inr ⟨r,right,less⟩))).elim
  exact ⟨⟨lo,hi⟩,SpliceView.Valid.old_middle_absent edit left right c.rays.vertex ⟨lo,hi⟩⟩

end DCH.Merger.Historical
