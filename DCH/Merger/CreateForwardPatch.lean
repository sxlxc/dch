module

public import DCH.Merger.CreateMarkerNarrow
public import DCH.Merger.ShortcutEdit
import Mathlib.Tactic

/-! Execute Create Shortcuts on the edited input after both certificate passes. The billed window is independent of the lengths of any inverted margins. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

open CreateShortcuts ShortcutRuns MarkerRead Cslib.Algorithms.Lean
variable {after_ : Sites tab p q} {n : ℕ}
  {left middle right : List CutGuard} {links : CutGuard → Links} {retained : Finset Shortcut}

def runForward {chain : List Point} {x : ℝ} (a b : ℝ) (cur : Reestablish.Cursor chain x)
    (cursor : List CutGuard) (get : CutGuard → Links) (rows : List Row) :
    TimeM ℕ (Result × List CutGuard) := do
  let us ← narrow a b rows
  execute a b cur cursor get us

def ArchivePatch.markers (patch : ArchivePatch part after_ n) :=
  MarkerSchedule.trimMarks i.toRight.1 j.toLeft.1 patch.window.live.markerSet

def ArchivePatch.runGaps (patch : ArchivePatch part after_ n)
    (eq : clippedRegion (upperClosure T) retained=clippedRegion (upperClosure T) H) :=
  (MarkerSchedule.trimGaps i.toRight.1 j.toLeft.1 patch.window.live.markerGaps).map (MarkerSchedule.recast eq)

theorem FringeInput.forward_renewal (h : FringeInput part prior v l r' T) (patch : ArchivePatch part after_ n)
    (eq : clippedRegion (upperClosure T) retained=clippedRegion (upperClosure T) H)
    (w : CreateShortcuts.Window i.toRight.1 j.toLeft.1 left middle right)
    (index : Extents T retained (left++middle++right))
    (table : JumpTable T (left++middle++right) links)
    (cur : Reestablish.Cursor (UpperChain (discretize T H)) v.old.1)
    (active : ∀s∈retained,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (retained : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := runForward i.toRight.1 j.toLeft.1 cur (middle++right) links patch.window.live.scanRows
    Renewed (forwardZone S T H) patch.markers (patch.runGaps eq) left middle right out.ret ∧
    out.time≤4140*v.fresh.length+280*patch.window.live.records.length+36691 := by
  have same : UpperChain (discretize T H)=UpperChain (discretize T retained) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,eq])
  let small := narrow i.toRight.1 j.toLeft.1 patch.window.live.scanRows
  have read := (patch.window.live.scan_reads.narrowed i.toRight.1 j.toLeft.1).recast eq
  have run_any {chain : List Point} (hc : chain=UpperChain (discretize T retained))
      (pos : Reestablish.Cursor chain v.old.1) :
      let out := execute i.toRight.1 j.toLeft.1 pos (middle++right) links small.ret
      Renewed (forwardZone S T H) patch.markers (patch.runGaps eq) left middle right out.ret ∧
      out.time≤690*openColumns chain i.toRight.1 j.toLeft.1+264*small.ret.length+1910 := by
    subst chain
    exact w.execute_correct ((h.forward_plan patch).retain eq) index table read pos
      (Ioo_subset_Icc_self h.guard_span) active sep
  obtain ⟨correct,work⟩ := run_any same cur
  have length_ : small.ret.length≤patch.window.live.scanRows.length := by
    dsimp only [small]
    rw [(narrow_run ..).1]
    exact crop_length ..
  have charge : small.time=16*patch.window.live.scanRows.length+1 := (narrow_run ..).2
  have sz := patch.window.live.scan_size
  have := h.guard_columns
  simp only [runForward,TimeM.ret_bind,TimeM.time_bind]
  refine ⟨correct,?_⟩
  change small.time+(execute _ _ cur _ links small.ret).time≤_
  omega

end Historical

end DCH.Merger
