module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.OldClipWings
import Mathlib.Tactic

/-! Read the center used by label renewal from the returned clipped
finger. The global filter is a specification of the two stopped walks. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView Cslib.Algorithms.Lean
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {marks : List MarkedVertex}
  {l r : Point} {v : SpliceView}

def readCenter (before after : List Point) (lo hi : ℝ) : TimeM ℕ (List Point) := do
  let l := MarkerGap.readWhile (fun p : Point => decide (lo≤p.1)) before
  let r := MarkerGap.readWhile (fun p : Point => decide (p.1≤hi)) after
  TimeM.tick (l.visits+r.visits+2*l.taken.length+4)
  pure (l.taken.reverse++r.taken)

theorem read_center {D : Finset Point} {pivot lo hi : ℝ}
    (c : Reestablish.Cursor (UpperChain D) pivot) (mid : pivot∈Icc lo hi) :
    let result := readCenter c.before c.after lo hi
    result.ret=centerPart (UpperChain D) lo hi ∧ result.time≤3*result.ret.length+6 := by
  let f (p : Point) := decide (lo≤p.1)
  let g (p : Point) := decide (p.1≤hi)
  let l := MarkerGap.readWhile f c.before
  let r := MarkerGap.readWhile g c.after
  have o := upperChain_increasing D
  rw [c.repr] at o
  obtain ⟨pre,post,_⟩ := List.pairwise_append.mp o
  have ls := MarkerGap.readWhile_spec f c.before (List.pairwise_reverse.mp pre) (by simp [f];grind)
  have rs := MarkerGap.readWhile_spec g c.after post (by simp [g];grind)
  change l.taken.reverse++r.taken=_ ∧ l.visits+r.visits+2*l.taken.length+4+0≤3*(l.taken.reverse++r.taken).length+6
  constructor
  · rw [centerPart,c.repr,List.filter_append,List.filter_reverse]
    symm
    congr 1
    · apply congrArg List.reverse
      exact (List.filter_congr (fun p m => by simp [f,(c.lower _ m).trans mid.2])).trans ls.1.symm
    · exact (List.filter_congr (fun p m => by simp [g,mid.1.trans (c.upper _ m).le])).trans rs.1.symm
  have lc : l.visits=l.taken.length+1 := (MarkerGap.readWhile_cost f c.before).2
  have rc : r.visits=r.taken.length+1 := (MarkerGap.readWhile_cost g c.after).2
  rw [lc,rc,List.length_append,List.length_reverse]
  omega

def applyLabels (c : Cursor) (L before after : List Point) (lo hi : ℝ) : TimeM ℕ (ClipFinger × List Point) := do
  let out := applyAt c L before after lo hi
  TimeM.tick ((apply c L).visits+out.work+12)
  let center ← readCenter out.before out.after lo hi
  pure (out,center)

/-- The old marked pivot supplies its two old owner fields and
adjacent handles. The new central owner list and clipped handle
are produced by the same `apply`. -/
structure LabelPass (S V T : Finset Point) (G : Finset Shortcut) (marks : List MarkedVertex)
    (v : SpliceView) (l r : Point)
    (prior : Reestablish.Cursor (UpperChain (discretize V G)) v.old.1) where
  at_ : Cursor
  source : at_.chain=marks
  same : at_.view v.fresh=v
  current : Rep S T (retain G (apply at_ v.fresh).discard) (apply at_ v.fresh).chain
  region : clippedRegion (upperClosure T) (retain G (apply at_ v.fresh).discard)=clippedRegion (upperClosure T) G
  owners : AnchorOwners v
  correct : owners.Correct G
  cursor : Reestablish.Cursor (UpperChain (discretize T G)) v.old.1
  before : cursor.before=(applyLabels at_ v.fresh prior.before prior.after l.1 r.1).ret.1.before
  after : cursor.after=(applyLabels at_ v.fresh prior.before prior.after l.1 r.1).ret.1.after
  center : (applyLabels at_ v.fresh prior.before prior.after l.1 r.1).ret.2=centerPart (UpperChain (discretize T G)) l.1 r.1
  time : (applyLabels at_ v.fresh prior.before prior.after l.1 r.1).time≤111*v.fresh.length+296


theorem label_pass (edit : v.Valid V T) (shrink : upperClosure T⊆upperClosure V)
    (rep : Rep S V G marks) (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (prior : Reestablish.Cursor (UpperChain (discretize V G)) v.old.1)
    (size : (centerPart (UpperChain (discretize T G)) l.1 r.1).length≤6*(v.fresh.length+2)) :
    Nonempty (LabelPass S V T G marks v l r prior) := by
  obtain ⟨c,source,view⟩ := cursor_of_view marks v (rep.points.trans edit.before.canonical.symm)
  have ready : Rep S V G c.chain := source ▸ rep
  have valid : (c.view v.fresh).Valid V T := by rw [view];exact edit
  have pivot : c.center.p=v.old := congrArg SpliceView.old view
  let here : Reestablish.Cursor (UpperChain (discretize V G)) c.center.p.1 :=
    ⟨prior.before,prior.after,prior.repr,by rw [pivot];exact prior.lower,by rw [pivot];exact prior.upper⟩
  obtain ⟨after_,_,region,_,_,bill,_,_⟩ := apply_correct c v.fresh ready valid shrink
  obtain ⟨⟨cursor,head_,tail_⟩,work⟩ := applyAt_correct c v.fresh ready valid shrink
    (l:=l) (r:=r) (by rw [view];exact left) (by rw [view];exact right) here
  let now : Reestablish.Cursor (UpperChain (discretize T G)) v.old.1 :=
    ⟨cursor.before,cursor.after,cursor.repr,by rw [←pivot];exact cursor.lower,by rw [←pivot];exact cursor.upper⟩
  let owners : AnchorOwners v := view ▸ c.owners v.fresh
  have transport {u v : SpliceView} (e : u=v) (a : AnchorOwners u) (ok : a.Correct G) :
      (e ▸ a : AnchorOwners v).Correct G := by cases e;exact ok
  have good : owners.Correct G := transport view _ (c.correct v.fresh ready)
  have mid : v.old.1∈Icc l.1 r.1 := ⟨(edit.old_left_link left).2.2.1.le,(edit.old_right_link right).2.2.1.le⟩
  obtain ⟨center,fee⟩ := read_center now mid
  change (readCenter cursor.before cursor.after l.1 r.1).ret=_ at center
  rw [head_,tail_] at center
  rw [show (readCenter now.before now.after l.1 r.1).ret=_ from (read_center now mid).1] at fee
  dsimp only [now] at fee
  rw [head_,tail_] at fee
  refine ⟨c,source,view,after_,region,owners,good,now,head_,tail_,center,?_⟩
  simp only [applyLabels,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,Nat.add_zero]
  dsimp only [here] at work fee
  omega

end DCH.Merger.ApplyShortcuts
