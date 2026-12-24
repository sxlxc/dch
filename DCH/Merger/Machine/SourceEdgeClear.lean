module

public import DCH.Merger.SourceFaceSelect
public import DCH.Merger.AppliedClipStitch
public import DCH.Merger.Machine.SourceEdgeFrame
import Mathlib.Tactic

/-! Clear the outgoing source fields of the changed shells. The resulting view is exact off the half-open update interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open SourceFace
variable {slots : SourceFace.Slots} {i : ℕ} {aux : ReverseFingers}

variable {m : Cell} {edge : Point → Option CutGuard}

variable {lo hi : Cell} {prior tail : List Cell} {V : Finset Point}
  {view : SpliceView}

variable {was : List Cell}

def clearShells (slots : SourceFace.Slots) : List Cell → TimeM ℕ SourceFace.Slots
  | [] => do
    TimeM.tick 1
    pure slots
  | c::cs => do
    TimeM.tick 8
    clearShells (Function.update slots c.addr ⟨none,none⟩) cs

theorem clear_time (slots : SourceFace.Slots) (xs : List Cell) :
    (clearShells slots xs).time=8*xs.length+1 := by
  induction xs generalizing slots with
  | nil => simp [clearShells]
  | cons a xs ih => simp [clearShells,ih];omega

theorem clear_spec (slots : SourceFace.Slots) (xs : List Cell) (i : ℕ) (p : Point) :
    ((clearShells slots xs).ret i).Has p ↔ (slots i).Has p ∧ i∉xs.map Cell.addr := by
  induction xs generalizing slots with
  | nil => simp [clearShells]
  | cons a xs ih =>
    simp only [clearShells,TimeM.ret_bind,ih,List.map_cons,List.mem_cons]
    by_cases eq : i=a.addr
    · subst i
      simp [SourceFace.Ports.Has]
    · simp [eq]

theorem ShellEdit.cleared (h : ShellEdit view V T was xs lo hi mid)
    (path : Thread heap root xs) (index : PortIndex was V H slots)
    (arc : Sweep.SourceEdge xs u w) (lt : u.point.1<w.point.1) (p : Point) :
    ((clearShells slots (lo::mid)).ret u.addr).Has p ↔
      (p∈ClippedChain T H ∧ Contact u.point w.point p) ∧ p.1∉Ico lo.point.1 hi.point.1 := by
  have physical : u.addr∈(lo::mid).map Cell.addr ↔ u.point.1∈Ico lo.point.1 hi.point.1 := by
    obtain ⟨pre,post,_,_,eq⟩ := h.change
    have ord := source_order h.after
    rw [eq] at path ord arc
    exact anchor_ids path ord arc.members.1
  rw [clear_spec,physical]
  constructor
  · rintro ⟨prior_,off⟩
    obtain ⟨old_,hit⟩ := (index u w (h.previous arc off) lt p).mp prior_
    exact ⟨⟨(h.exterior arc lt off hit).mp old_,hit⟩,mt (h.bounds arc lt p hit).mp off⟩
  · rintro ⟨⟨now,hit⟩,miss⟩
    have off := mt (h.bounds arc lt p hit).mpr miss
    exact ⟨(index u w (h.previous arc off) lt p).mpr ⟨(h.exterior arc lt off hit).mpr now,hit⟩,off⟩

end ClipAccess

end DCH.Merger.Physical.PaperReplace
