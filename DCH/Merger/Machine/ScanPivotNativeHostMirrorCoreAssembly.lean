module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreLinked
import Mathlib.Tactic

/-! Build the directional incidence structure for every ordered site archive. Charge allocation, preparation, the machine trace and recycling. -/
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

open FingerTree.Code.Flow
local notation "queries_" => (refs id (queue g ps))
local notation "events_" => (refs id (targets g ss))
local notation "markers_" => (rows g ss (markerAt id))

variable {loc : SiteEnd S V G → ℕ}

/-- Preparing the two streams includes a source pass, reversing a
direction, comparing adjacent endpoints and orienting the targets.
Station pointers are carried by the ordered input sites. -/
def prepareWork (g : Bool) (ss : Sites table a b) (ps : List Point) :=
  8*ps.length + 14*(ss.records.length+1) + 6*(jobs g ss ps).length + 12

structure Assembly (h u : Storage) (id : Plan.Map) (g : Bool) (ss : Sites table a b)
    (ps : List Point) (loc : SiteEnd S V G → ℕ) (cost : ℕ) where
  blank : Storage
  staged : Storage
  result : Memory
  alloc : ℕ
  emit : ℕ
  finish : ℕ
  stock : Plan.Stock h id (jobs g ss ps) blank alloc
  write : Plan.Fill blank id (buffers id g ss ps) staged emit
  scan : Sweep staged id g ss ps result
  rewrite : Plan.Fill result.heap id (nodes g id loc (sites g ss)) u finish
  charge : cost=prepareWork g ss ps+alloc+emit+scan.time+finish

theorem assemble (h : Storage) (g : Bool) (ss : Sites table a b) (inc : Plan.Increasing ps)
    (loc : SiteEnd S V G → ℕ) :
    ∃id u cost,∃run : Assembly h u id g ss ps loc cost,
      Linked h u id g ss ps loc ∧ cost≤54*(ps.length+ss.records.length+1)+16 ∧
      run.scan.space≤h.keys.card+ps.length+ss.records.length+1 ∧
      u.keys.card≤h.keys.card+ps.length+ss.records.length+1 := by
  have unique := jobs_nodup g ss inc
  obtain ⟨id,j,s⟩ := Plan.stock h unique
  have live : ∀x∈(buffers id g ss ps).map Prod.fst,id x∈j.keys := by
    rw [fst_buffers];exact s.spec.live
  obtain ⟨k,f⟩ := Plan.fill live
  have w := streams s f inc
  obtain ⟨n,c,time,space,keys,frame,out⟩ := w.run inc

  have events : ∀x∈(nodes g id loc (sites g ss)).map Prod.fst,id x∈n.heap.keys := by
    rw [keys]
    exact fun x m => w.live _ (nodes_subset _ m)
  obtain ⟨u,finish⟩ := Plan.fill events
  have final_ := linked w inc keys frame out finish
  let run : Assembly h u id g ss ps loc _ := ⟨j,k,n,_,_,_,s,f,c,finish,rfl⟩
  have count := counts g ss ps
  have len := congrArg List.length (fst_buffers id g ss ps)
  have replaced := congrArg List.length (nodes_jobs g ss id loc)
  rw [List.length_map] at len
  rw [List.length_map,List.length_reverse,List.length_map] at replaced
  have size := w.size
  have finalSize := final_.size
  refine ⟨id,u,_,run,final_,?_,?_,?_⟩
  · unfold prepareWork
    omega
  · change c.space≤_
    omega
  omega

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
