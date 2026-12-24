module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreHigh
import Mathlib.Tactic

/-! Derive the lost-equality incidence stream by a costed pass over the actual station tour. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Axis
open Historical GuardIndex ReversePatch ReversePatch.Links
variable {S V : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {tab : CandidateTable V}
  {a b z : SiteEnd S V G} {ss : Sites table a b}
  {rev : Opposite (K:=K) tab ss.bands}
  {g : ReversePatch.Links.Store} {xs : ReversePatch.Tape} {q r : Ref}
  {id : Plan.Map} {tip : Point} {cost : ℕ}

open ReversePatch.Spine Cslib.Algorithms.Lean

/-- Restore the two pivot fields by reading only the ordered search tape,
its stored edge labels and its direction bits. Charge each filtering step
and both output field reads in addition to the existing hit sweep. -/
def incidents (d : Bool) (g : ReversePatch.Links.Store) (cache : Spine.Cache)
    (xs : ReversePatch.Tape) : TimeM ℕ LostStore := do
  TimeM.tick (5*xs.length+1)
  startLost g cache.edges.moving (RemovedFrom cache.regs.bits (!d) xs)

theorem rebuilt {cache : Spine.Cache} (old : Cached d g cache ss rev)
    (cv : Cover ss rev xs) :
    (incidents d g cache xs).ret=cache.regs.moving ∧
    (incidents d g cache xs).time≤93*xs.length+5 := by
  have chosen := old.stored.divides.flip.removed (cv.2.trans List.perm_append_comm)
  have perm := chosen.flatMap_right (hits g cache.edges.moving)
  have unique := old.stored.one.perm perm.symm
  obtain ⟨valid,work⟩ := initialized unique
  simp only [incidents,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick]
  refine ⟨?_,?_⟩
  · have same := Matches.perm valid perm
    funext p
    apply Option.ext
    intro i
    let v : LostEquality.Entry Ref := ⟨p.1,p.2,i⟩
    exact (same v).trans (old.stored.moving v).symm
  have bound := RemovedFrom.length (bits:=cache.regs.bits) (d:=!d) (xs:=xs)
  omega

end Axis

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
