module

public import DCH.Merger.Coalescence
import Mathlib.Tactic

/-! When an old reverse streak ends at a new crossing in the packet, one
old open boundary splitter grows by precisely a prefix or suffix of the
fresh keys. The old block may be arbitrarily large. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {V T S : Finset Point} {K : Finset Shortcut}

/-- The orientation chooses the two complementary boundary cases in one
ordered source decomposition. -/
theorem SpliceView.Valid.extension_parts {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (p e f q y : ℝ)
    (pl : p≤l.1) (le_ : l.1<e) (eo : e<v.old.1) (of_ : v.old.1<f) (fr : f<r.1) (rq : r.1≤q)
    (yl : l.1<y) (yr : y<r.1) :
    closedPart (UpperChain T) p y=closedPart (UpperChain V) p e++v.fresh.filter (fun z => decide (z.1≤y)) ∧
    closedPart (UpperChain T) y q=v.fresh.filter (fun z => decide (y≤z.1))++closedPart (UpperChain V) f q := by
  have all := edit.join_parts left right p e f q pl le_ eo of_ fr rq
  have pre (z : Point) (h : z∈closedPart (UpperChain V) p e) : z.1≤l.1 :=
    edit.left_target_covers left (mem_upperChain.mp (List.mem_filter.mp h).1) ((of_decide_eq_true (List.mem_filter.mp h).2 : z.1∈Icc p e).2.trans_lt eo)
  have post (z : Point) (h : z∈closedPart (UpperChain V) f q) : r.1≤z.1 :=
    edit.right_target_covers right (mem_upperChain.mp (List.mem_filter.mp h).1) (of_.trans_le ((of_decide_eq_true (List.mem_filter.mp h).2 : z.1∈Icc f q).1))
  have hi : y≤q := yr.le.trans rq
  have lo : p≤y := pl.trans yl.le
  constructor
  · have sub : closedPart (UpperChain T) p y=(closedPart (UpperChain T) p q).filter (fun z => decide (z.1≤y)) := by
      unfold closedPart
      rw [List.filter_filter]
      apply List.filter_congr
      intro z _; grind
    have restore : (closedPart (UpperChain V) p e).filter (fun z => decide (z.1≤y))=closedPart (UpperChain V) p e :=
      List.filter_eq_self.mpr (fun z m => decide_eq_true ((pre z m).trans yl.le))
    have empty : (closedPart (UpperChain V) f q).filter (fun z => decide (z.1≤y))=[] :=
      List.filter_eq_nil_iff.mpr (fun z m => by simp [not_le_of_gt (yr.trans_le (post z m))])
    rw [sub,all,List.filter_append,List.filter_append,restore,empty,List.append_nil]
  · have sub : closedPart (UpperChain T) y q=(closedPart (UpperChain T) p q).filter (fun z => decide (y≤z.1)) := by
      unfold closedPart
      rw [List.filter_filter]
      apply List.filter_congr
      intro z _; grind
    have restore : (closedPart (UpperChain V) f q).filter (fun z => decide (y≤z.1))=closedPart (UpperChain V) f q :=
      List.filter_eq_self.mpr (fun z m => decide_eq_true (yr.le.trans (post z m)))
    have empty : (closedPart (UpperChain V) p e).filter (fun z => decide (y≤z.1))=[] :=
      List.filter_eq_nil_iff.mpr (fun z m => by simp [not_le_of_gt ((pre z m).trans_lt yl)])
    rw [sub,all,List.filter_append,List.filter_append,restore,empty,List.nil_append]

/-- The omitted side can be filled by a midpoint of the opposite incident
edge. Thus extension on one side requires just its own lost old crossing. -/
theorem SpliceView.Valid.extend_left {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) {p e y : ℝ}
    (pl : p≤l.1) (old : e∈Ioo l.1 v.old.1) (current : y∈Ioo l.1 r.1) :
    closedPart (UpperChain T) p y=closedPart (UpperChain V) p e++v.fresh.filter (fun z => decide (z.1≤y)) := by
  obtain ⟨f,lo,hi⟩ := exists_between (edit.old_right_link right).2.2.1
  exact (edit.extension_parts left right p e f r.1 y pl old.1 old.2 lo hi le_rfl current.1 current.2).1

theorem SpliceView.Valid.extend_right {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) {q f y : ℝ}
    (rq : r.1≤q) (old : f∈Ioo v.old.1 r.1) (current : y∈Ioo l.1 r.1) :
    closedPart (UpperChain T) y q=v.fresh.filter (fun z => decide (y≤z.1))++closedPart (UpperChain V) f q := by
  obtain ⟨e,lo,hi⟩ := exists_between (edit.old_left_link left).2.2.1
  exact (edit.extension_parts left right l.1 e f q y le_rfl lo hi old.1 old.2 rq current.1 current.2).2

end DCH.Merger
