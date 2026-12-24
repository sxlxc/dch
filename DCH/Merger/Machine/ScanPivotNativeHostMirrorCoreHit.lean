module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreIncidents
import Mathlib.Tactic

/-! Every issued lost-equality pointer originates at the current station or at its stored successor. -/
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

open ReversePatch.Spine
theorem next_mem (path : ReversePatch.Links.Path g q xs none)
    (mem : r∈q::refs xs) : g.next r∈refs xs++[none] := by
  induction xs generalizing q with
  | nil =>
    obtain rfl := List.mem_singleton.mp mem
    rw [path.first_edge.1]
    exact first_mem _ _
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|in_
    · rw [path.first_edge.1]
      exact first_mem _ _
    exact .tail _ (ih (List.isChain_cons_cons.mp path).2 in_)

theorem hit_ref {cache : Spine.Cache} {p : Point} {f : Bool}
    (old : Cached d g cache ss rev) (cv : Cover ss rev xs)
    (ok : ReversePatch.Links.Valid g xs)
    (hit : cache.regs.moving (p,f)=some r) : r∈none::refs xs := by
  let v : LostEquality.Entry Ref := ⟨p,f,r⟩
  have contact := (old.stored.moving v).mp hit
  obtain ⟨x,mx,here⟩ := List.mem_flatMap.mp contact
  have mem : x∈xs := cv.2.mem_iff.mpr (List.mem_append_right _ mx)
  have mr : ref x∈refs xs := List.mem_map_of_mem mem
  have selected {i : Ref} {side : Bool} {test : Bool}
      (m : v∈if test then faceHit g cache.edges.moving side i else []) : r=i := by
    split at m
    · unfold faceHit at m
      split at m
      · exact congrArg LostEquality.Entry.contact (List.mem_singleton.mp m)
      cases m
    cases m
  rcases List.mem_append.mp here with m|m
  · rw [selected m]
    exact .tail _ mr
  rw [selected m]
  have next := next_mem ok.chain (.tail _ mr)
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at next ⊢
  tauto

end Axis

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
