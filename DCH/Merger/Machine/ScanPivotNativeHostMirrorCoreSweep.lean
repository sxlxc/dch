module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBuffers
import Mathlib.Tactic

/-! Run the six-block incidence program and decode the exact outward guard pointer at each signed source column. -/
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

def startScan (h : Storage) (es vs : List Incidence.Cell) : Memory :=
  ⟨fun i => match i.val with
    | 0 => Incidence.head es
    | 1 => Incidence.head vs
    | _ => .nil,h⟩

abbrev Sweep (k : Storage) (id : Plan.Map) (g : Bool) (ss : Sites table a b)
    (ps : List Point) (n : Memory) :=
  (machine Incidence.blocks).Call
    (Incidence.At 0 (startScan k (refs id (queue g ps)) (refs id (targets g ss))))
    (Incidence.At 5 n)

theorem Streams.uniq (w : Streams h k id g ss ps) (inc : Plan.Increasing ps) :
    ((queries_).map Prod.fst).Nodup := by
  have nd := (List.nodup_append.mp (jobs_nodup g ss inc)).1
  have inj : Set.InjOn id {x | x∈(queue g ps).map Prod.fst} := fun _ mx _ my =>
    w.inj _ (List.mem_append_left _ mx) _ (List.mem_append_left _ my)
  have on : ((queue g ps).map Prod.fst |>.map id).Nodup :=
    (List.nodup_map_iff_inj_on nd).mpr inj
  simp only [refs,List.map_map] at on ⊢
  exact on

theorem Streams.run (w : Streams h k id g ss ps) (inc : Plan.Increasing ps) :
    ∃n : Memory,∃c : Sweep k id g ss ps n,
      c.time≤9*(jobs g ss ps).length+1 ∧ c.space≤k.keys.card ∧ n.heap.keys=k.keys ∧
      Incidence.Frame k n.heap queries_ ∧
      GuardSeek.Fingers n.heap g markers_ queries_ := by
  obtain ⟨n,c,time,space,keys,frame,out⟩ := Incidence.initialize_links queries_ events_
    (startScan k queries_ events_) (w.uniq inc) w.query w.events rfl rfl rfl rfl (queue_order _ _ inc)
  refine ⟨n,c,?_,space,keys,frame,?_⟩
  · simpa only [jobs,refs,List.length_append,List.length_map] using time
  intro z m
  have rd := (out z m).1
  rw [targets_eq] at rd
  have invol : key g (key g z.2)=z.2 := by cases g <;> simp [key]
  have hit := GuardSeek.bracket_head g markers_ (key g z.2) (archive g ss (markerAt id)).sorted
  rw [invol] at hit
  exact rd.trans (congrArg some hit)

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
