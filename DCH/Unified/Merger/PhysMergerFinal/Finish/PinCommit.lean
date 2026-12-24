module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinIndex
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationCommit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinIncoming
import Mathlib.Tactic

/-! Shortening changes only cut guards, cut caches, and locator marks, leaving the physical pin words unchanged. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable {a' : Body q c}


open Tip
open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row}

theorem Replayed.detach_cache (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (mv : v ∈ job.data.all) (start_ : Hull.Field job.ext v.cache 8 word) :
    Hull.Field a'.dst v.cache 8 word := by
  have other (fl : flip = true) : v.cache ≠ u p := by
    obtain ⟨q,mq,e⟩ := List.mem_map.mp (c.read.pivot_in actual fl)
    have off := replay.data.projection
    intro same
    have nd := replay.data.body
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
    have dis := nd.1.1.1.2.2
    rw [off.all] at dis
    exact dis _ (List.mem_map_of_mem (List.mem_map_of_mem mq)) _
      (List.mem_map_of_mem (List.mem_map_of_mem mv))
      ((off.addr _ mq).trans (e.trans (same.symm.trans (off.cache _ mv).symm)))
  obtain ⟨_,_,left,right,eq⟩ := a'.shorten actual edit old
  have st := replay.cache actual edit mv start_
  unfold Hull.Field
  rw [eq,detached_off other,right.same,left.same]
  exact st

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
