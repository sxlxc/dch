module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowCursor
public import DCH.Merger.MarkerScheduleRetain
import Mathlib.Tactic

/-! Compose marker reading, extent traversal, local renewal and installation. Only the visited extents and compressed blocks enter the bound. -/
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

open MarkerRead (Row walk Reads)
variable {rows : List Row} {old : List CutGuard} {K : Finset Shortcut}

def Blocks (T : Finset Point) (old : List CutGuard) (gs : List (MarkerGap S T H)) (blocks : List Block) :=
  ∃parts,Fits old blocks parts ∧ (data parts).Pairwise (fun p q => p.1<q.1) ∧
    ∀m∈gs,∀p,p.1∈m.slab → (p∈data parts ↔ p∈upperVertices T)

theorem Window.renew_correct (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r)) (read : Reads rows E gs) (fit : Blocks T (l++mid++r) gs blocks)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := renew b (mid++r) rows blocks
    Renewed Z E gs l mid r out.ret ∧
    out.time≤236*blocks.length+264*rows.length+125*mid.length+75 := by
  have input : Input T H E gs (l++mid++r) (rows.flatMap Row.columns) blocks :=
    ⟨index,read.sorted,read.names,fit⟩
  obtain ⟨good,paid⟩ := w.result plan input active sep
  obtain ⟨eq,bill⟩ := collect_correct (fun g m => (w.meets g m).1) w.after_
  simp only [renew,TimeM.ret_bind,TimeM.time_bind,TimeM.time_pure,TimeM.ret_pure,TimeM.time_tick,
    MarkerRead.result,MarkerRead.cost,eq,read.runs]
  refine ⟨good,?_⟩
  rw [MarkerRead.count] at paid
  have := read.count_runs
  omega

theorem Window.renew_retained (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (eq : clippedRegion (upperClosure T) K=clippedRegion (upperClosure T) H)
    (index : Extents T K (l++mid++r)) (read : Reads rows E gs) (fit : Blocks T (l++mid++r) gs blocks)
    (active : ∀s∈K,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (K : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := renew b (mid++r) rows blocks
    Renewed Z E (gs.map (MarkerSchedule.recast eq)) l mid r out.ret ∧
    out.time≤236*blocks.length+264*rows.length+125*mid.length+75 := by
  apply w.renew_correct (plan.retain eq) index ⟨read.sorted,read.names,?_⟩ _ active sep
  · exact read.runs.trans (MarkerSchedule.same_columns eq).symm
  · obtain ⟨parts,h,sorted,members⟩ := fit
    refine ⟨parts,h,sorted,?_⟩
    intro m mm
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp mm
    exact members g mg

end CreateShortcuts

end DCH.Merger
