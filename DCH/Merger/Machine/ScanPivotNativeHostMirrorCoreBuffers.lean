module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreJobs
import Mathlib.Tactic

/-! Allocate and materialize the ordered sources and targets as machine-readable incidence streams. -/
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
variable {ps : List Point} {j : Storage} {c₁ c₂ cost : ℕ}

def buffers (id : Plan.Map) (g : Bool) (ss : Sites table a b) (ps : List Point) :=
  stream id (queue g ps) ++ stream id (targets g ss)

theorem fst_buffers (id : Plan.Map) (g : Bool) (ss : Sites table a b) (ps : List Point) :
    (buffers id g ss ps).map Prod.fst=jobs g ss ps := by
  rw [buffers,List.map_append,stream_labels,stream_labels,jobs]

structure Streams (h k : Storage) (id : Plan.Map) (g : Bool) (ss : Sites table a b)
    (ps : List Point) : Prop extends Plan.Reserved h id (jobs g ss ps) k where
  query : Incidence.Stream k (refs id (queue g ps))
  events : Incidence.Stream k (refs id (targets g ss))

theorem streams (stock : Plan.Stock h id (jobs g ss ps) j c₁)
    (fill : Plan.Fill j id (buffers id g ss ps) k c₂) (inc : Plan.Increasing ps) :
    Streams h k id g ss ps := by
  have res := stock.spec
  have ready := fill.loaded (by rw [fst_buffers];exact jobs_nodup g ss inc)
    (by rw [fst_buffers];exact res.inj)
  refine ⟨⟨?_,?_,?_,res.away,res.inj,?_⟩,?_,?_⟩
  · intro i m
    refine (fill.unchanged ?_).trans (res.old _ m)
    rw [fst_buffers]
    exact fun _ mem eq => res.away _ mem (eq ▸ m)
  · rw [fill.keys];exact res.keep
  · rw [fill.keys];exact res.live
  · rw [fill.keys];exact res.size
  · exact stream_ready fun z mz => ready z (List.mem_append_left _ mz)
  exact stream_ready fun z mz => ready z (List.mem_append_right _ mz)

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
