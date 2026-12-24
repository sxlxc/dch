module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreArchive
import Mathlib.Tactic

/-! Prepare the two streams consumed by the verified incidence machine, in increasing signed order. -/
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

namespace Guide
open Historical GuardIndex
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Line" => GuardSeek.Row S V G
variable {a b : SiteEnd S V G} {ss : Sites table a b} {g : Bool}

variable {id : Plan.Map} {xs ys : List (Plan.Label × ℝ)} {u : Storage}
abbrev Key := Plan.Label × ℝ

def refs (id : Plan.Map) (xs : List Key) : List Incidence.Cell :=
  xs.map fun x => (id x.1,x.2)

def request (x : ℝ) (next : Word) : Plan.Row := fun f => match f.val with
  | 0 => .scalar x
  | 1 => next
  | _ => .nil

/-- One lookahead suffices to produce the next pointer on a stream. -/
def stream (id : Plan.Map) : List Key → Plan.Entries
  | [] => []
  | x::xs =>
    let next := (xs.head?.map (fun y => Word.ptr (id y.1))).getD .nil
    (x.1,request x.2 next)::stream id xs

theorem stream_labels (id : Plan.Map) (xs : List Key) :
    (stream id xs).map Prod.fst=xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [stream,List.map_cons,List.map_cons,ih]

theorem stream_ready (ready : Plan.Loaded h id (stream id xs)) :
    Incidence.Stream h (refs id xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [stream] at ready
    have head := ready _ List.mem_cons_self
    dsimp only at head
    refine ⟨?_,?_,ih (fun _ m => ready _ (.tail _ m))⟩
    · simp only [FingerTree.Code.read,head]
      rfl
    simp only [FingerTree.Code.read,head]
    cases xs <;> rfl

def queue (g : Bool) (ps : List Point) : List Key :=
  (if g then ps.reverse else ps).map (fun p => (.record p,key g p.1))

def targets (g : Bool) (ss : Sites table a b) : List Key :=
  (sites g ss).reverse.map (fun p => (.sample p.point,faceKey g p))

def markerAt (id : Plan.Map) (p : End) := id (.sample p.point)

theorem targets_eq (g : Bool) (ss : Sites table a b) (id : Plan.Map) :
    refs id (targets g ss)=(rows g ss (markerAt id)).reverse.map (GuardSeek.slot g) := by
  simp only [refs,targets,rows,List.map_reverse,List.map_map]
  rfl

theorem queue_order {ps : List Point} (g : Bool) (id : Plan.Map) (inc : Plan.Increasing ps) :
    (refs id (queue g ps)).Pairwise (fun x y => x.2≤y.2) := by
  unfold refs queue
  rw [List.pairwise_map,List.pairwise_map]
  cases g
  · exact inc.imp (fun lt => lt.le)
  exact List.pairwise_reverse.mpr (inc.imp (fun lt => neg_le_neg lt.le))

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
