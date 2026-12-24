module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateVisitBound
import Mathlib.Tactic

/-! One direction of Create Shortcuts from the marked records and the two local fingers. No list of gaps, expanded source vertices or precomputed blocks is an input to the operation. -/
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

open MarkerRead (Reads Row walk)
variable {get : CutGuard → Links} {rows : List Row} {xs : List Point} {x : ℝ}

def sweep (b : ℝ) (cursor : List CutGuard) (get : CutGuard → Links)
    (rows : List Row) (xs : List Point) : TimeM ℕ (Result × List CutGuard) := do
  let (old,_) ← collect b cursor
  let chunks ← pack get old xs
  let (markers,runs) ← walk rows
  let out ← batch old markers runs chunks
  TimeM.tick 12
  pure out

theorem Window.sweep_correct (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r)) (table : JumpTable T (l++mid++r) get)
    (read : Reads rows E gs) (sorted : Sorted xs) (clipped : Scanned T H a b xs)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := sweep b (mid++r) get rows xs
    Renewed Z E gs l mid r out.ret ∧
    out.time≤252*xs.length+264*rows.length+398*mid.length+76 := by
  have fits := packed_blocks w index plan table sorted (fun p m => clipped p (Ioo_subset_Ioc_self m))
  obtain ⟨ok,paid⟩ := w.renew_correct plan index read fits active sep
  obtain ⟨work,len⟩ := pack_cost get mid xs
  have eq := (collect_correct (fun g m => (w.meets g m).1) w.after_).1
  simp only [renew,sweep,TimeM.ret_bind,TimeM.time_bind,TimeM.time_pure,TimeM.ret_pure,
    TimeM.time_tick,eq] at ok paid ⊢
  exact ⟨ok,by omega⟩

def execute {chain : List Point} {x : ℝ} (a b : ℝ) (cur : Reestablish.Cursor chain x)
    (cursor : List CutGuard) (get : CutGuard → Links) (rows : List Row) :
    TimeM ℕ (Result × List CutGuard) := do
  let buf := cur.collect a b
  TimeM.tick (8*buf.work)
  sweep b cursor get rows buf.middle

theorem Window.execute_correct (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r)) (table : JumpTable T (l++mid++r) get)
    (read : Reads rows E gs) (cur : Reestablish.Cursor (UpperChain (discretize T H)) x)
    (inside : x∈Icc a b)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := execute a b cur (mid++r) get rows
    Renewed Z E gs l mid r out.ret ∧
    out.time≤690*openColumns (UpperChain (discretize T H)) a b+264*rows.length+1910 := by
  obtain ⟨ord,scan_,count,bill⟩ := cursor_read cur inside
  have length_ := w.visits index sep scan_
  obtain ⟨correct,work⟩ := w.sweep_correct plan index table read ord scan_ active sep
  simp only [execute,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick]
  exact ⟨correct,by omega⟩

end CreateShortcuts

end DCH.Merger
