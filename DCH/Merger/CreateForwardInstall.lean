module

public import DCH.Merger.CreateWindowWrites
import Mathlib.Tactic

/-! Forward renewal and both endpoint installations on the published marker rows. Its coefficient on the new record count will be paid by the archive potential. -/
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
  {old : List CutGuard} {links : CutGuard → Links} {retained : Finset Shortcut} {edge : Fields}

def installForward {chain : List Point} {x : ℝ} (a b : ℝ) (cur : Reestablish.Cursor chain x)
    (edge : Fields) (get : CutGuard → Links) (rows : List Row) : TimeM ℕ LinkResult := do
  let us ← narrow a b rows
  place a (cur.collect a b) edge get us

def ArchivePatch.Installed (patch : ArchivePatch part after_ n)
    (eq : clippedRegion (upperClosure T) retained=clippedRegion (upperClosure T) H)
    (old : List CutGuard) (out : LinkResult) : Prop :=
  ∃left middle right,Placed (forwardZone S T H) patch.markers (patch.runGaps eq)
    i.toRight.1 j.toLeft.1 old left middle right out

theorem FringeInput.install (h : FringeInput part prior v l r' T) (patch : ArchivePatch part after_ n)
    (eq : clippedRegion (upperClosure T) retained=clippedRegion (upperClosure T) H)
    (index : Extents T retained old) (table : JumpTable T old links) (inc : Incidences old edge)
    (cur : Reestablish.Cursor (UpperChain (discretize T H)) v.old.1)
    (active : ∀s∈retained,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (retained : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := installForward i.toRight.1 j.toLeft.1 cur edge links patch.window.live.scanRows
    patch.Installed eq old out.ret ∧
    out.time≤4380*v.fresh.length+306*patch.window.live.records.length+38840 := by
  have same : UpperChain (discretize T H)=UpperChain (discretize T retained) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,eq])
  let small := narrow i.toRight.1 j.toLeft.1 patch.window.live.scanRows
  have read := (patch.window.live.scan_reads.narrowed i.toRight.1 j.toLeft.1).recast eq
  have run_any {chain : List Point} (hc : chain=UpperChain (discretize T retained))
      (pos : Reestablish.Cursor chain v.old.1) :
      let out := place i.toRight.1 (pos.collect i.toRight.1 j.toLeft.1) edge links small.ret
      patch.Installed eq old out.ret ∧
      out.time≤730*openColumns chain i.toRight.1 j.toLeft.1+290*small.ret.length+2033 := by
    subst chain
    obtain ⟨left,middle,right,rfl,w⟩ := CreateShortcuts.Window.split (a:=i.toRight.1) (b:=j.toLeft.1) index.order
    obtain ⟨correct,work⟩ := w.place ((h.forward_plan patch).retain eq) index table inc read pos
      (Ioo_subset_Icc_self h.guard_span) active sep
    exact ⟨⟨left,middle,right,correct⟩,work⟩
  obtain ⟨correct,work⟩ := run_any same cur
  have length_ : small.ret.length≤patch.window.live.scanRows.length := by
    dsimp only [small]
    rw [(narrow_run ..).1]
    exact crop_length ..
  have charge : small.time=16*patch.window.live.scanRows.length+1 := (narrow_run ..).2
  have sz := patch.window.live.scan_size
  have := h.guard_columns
  simp only [installForward,TimeM.ret_bind,TimeM.time_bind]
  refine ⟨correct,?_⟩
  change small.time+(place _ _ edge links small.ret).time≤_
  omega

end Historical

end DCH.Merger
