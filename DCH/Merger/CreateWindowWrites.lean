module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateApplyIncidence
import Mathlib.Tactic

/-! Install the renewed incidences while the local scan still has its old row list. Only rows touched by the call are revisited. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

open ApplyShortcuts (facePoint extent_end Predecessor)
variable {old : List CutGuard} {g h : CutGuard} {p q : Point}
  {edge : Point → Option CutGuard} {buf : Reestablish.Buffer} {x : ℝ}

open MarkerRead (Row walk Reads)
variable {links : CutGuard → Links} {rows : List Row} {xs : List Point}

theorem Window.change (w : Window a b l mid r) (fresh : List CutGuard) :
    Change (l++mid++r) mid fresh (l++fresh++r) := by
  refine ⟨(sub ..).subset,?_⟩
  intro g
  have disl (m : g∈l) (n : g∈mid) := (w.before _ m).not_ge (w.meets _ n).2
  have disr (m : g∈r) (n : g∈mid) := (w.after_ _ m).not_ge (w.meets _ n).1
  simp only [List.mem_append]
  tauto

theorem body_length (mid : List CutGuard) (links : CutGuard → Links) (rows : List Row)
    (xs : List Point) (ord : Ordered mid) (inc : Reads rows E gs) :
    (body mid links rows xs).ret.2.length≤mid.length+2*rows.length := by
  let chunks := (pack links mid xs).ret
  let ms := rows.flatMap Row.columns
  let vs := columns chunks
  let runs := intervals (pairs gs)
  let out := create mid ms vs runs
  have sub : out.saved.Sublist mid := (ShortcutGuardScan.spec mid ms ord inc.sorted).1
  have size : out.newCuts.length≤runs.length := count_chords runs _
  have count := inc.count_runs
  have extra : runs.length=gs.length := by simp [runs,intervals,pairs]
  simp only [body,TimeM.ret_bind,TimeM.ret_pure,MarkerRead.result,inc.runs,batch_data]
  change out.index.length≤_
  rw [Result.index,List.length_merge,List.length_map]
  have := sub.length_le
  omega

abbrev LinkResult := (Result × List CutGuard) × Fields

def place (a : ℝ) (buf : Reestablish.Buffer) (edge : Fields) (links : CutGuard → Links)
    (rows : List Row) : TimeM ℕ LinkResult := do
  TimeM.tick (8*buf.work)
  let mid ← trace edge a (fromBuffer buf)
  let out ← body mid links rows buf.middle
  let fields ← patchLinks edge mid out.2
  pure (out,fields)

structure Placed (Z : Set ℝ) (E : Finset Point) (gs : List (MarkerGap S T H))
    (a b : ℝ) (old l mid r : List CutGuard) (o : LinkResult) : Prop where
  split : old=l++mid++r
  window : Window a b l mid r
  installed : Renewed Z E gs l mid r o.1
  incidences : Incidences (l++o.1.2++r) o.2

theorem Window.place (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r)) (table : JumpTable T (l++mid++r) links)
    (inc : Incidences (l++mid++r) edge)
    (read : Reads rows E gs) (cur : Reestablish.Cursor (UpperChain (discretize T H)) x)
    (inside : x∈Icc a b)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := CreateShortcuts.place a (cur.collect a b) edge links rows
    Placed Z E gs a b (l++mid++r) l mid r out.ret ∧
    out.time≤730*openColumns (UpperChain (discretize T H)) a b+290*rows.length+2033 := by
  let buf := cur.collect a b
  have ord := index.order.sublist (sub ..)
  have walk_ := bufferWalk cur inside
  have seen := (w.inspect walk_ index sep inc).1
  obtain ⟨result,time⟩ := w.on_cursor plan index table inc read cur inside active sep
  simp only [onCursor,onBuffer,TimeM.ret_bind,TimeM.time_bind,seen,TimeM.time_tick] at result time
  have mem := w.visits index sep walk_.scan
  have count := (cursor_read cur inside).2.2.1
  have n := body_length mid links rows buf.middle ord read
  have changed := w.change (body mid links rows buf.middle).ret.2
  obtain ⟨done,bill⟩ := changed.update index.order result.index.order inc
  simp only [CreateShortcuts.place,TimeM.ret_bind,TimeM.time_bind,TimeM.time_pure,TimeM.ret_pure,seen,TimeM.time_tick]
  refine ⟨⟨rfl,w,result,done⟩,?_⟩
  dsimp only [buf] at n bill
  omega

end CreateShortcuts

end DCH.Merger
