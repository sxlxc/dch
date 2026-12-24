module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RestoredRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneCache
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookMarks
import Mathlib.Tactic

/-! Recover cache rows and tagged lane chains after stripping the index slots and the spine overlay. -/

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
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


open TaggedBridgeSearch
theorem node_free (nd : x.bodyIds.Nodup) (m : i ∈ x.all.map Loc.node) :
    i ∉ x.all.map Loc.addr ∧ i ∉ Extract.area x := by
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have off := nd.1.1.2.2
  have l : i ∈ x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node :=
    List.mem_append_right _ m
  refine ⟨fun n => off _ (List.mem_append_left _ n) _ m rfl,?_⟩
  intro hit
  simp only [Extract.area,List.mem_append] at hit
  rcases hit with (a|b)|c
  · exact off _ (List.mem_append_right _ a) _ m rfl
  · exact nd.1.2.2 _ l _ b rfl
  exact nd.2.2 _ (List.mem_append_left _ l) _ c rfl

theorem read_cache (raw : Raw x root tab g) (free : x.Unanchored) (mv : v ∈ x.all) :
    (GraphRows.body x g).lookup v.cache = some (cacheRow v) := by
  have nd := raw.unique_body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have at_ : v.cache ∈ x.all.map Loc.cache := List.mem_map_of_mem mv
  have off : v.cache ∉ x.all.map Loc.addr := fun n => nd.1.1.1.2.2 _ n _ at_ rfl
  have key : v.cache ∈ x.bodyIds := by simp [Data.bodyIds,Data.ids,at_]
  obtain ⟨_,rd,eq⟩ := raw.cache v mv
  rw [GraphRows.body,mapped_read _ key rd,GraphRows.stripped,ite_eq_right off,eq,cached,free _ mv]
  apply congrArg some
  funext j;fin_cases j <;> rfl

theorem Replayed.tagged (replay : a'.Replayed x tags)
    (raw : Raw x c.plan.hull.root tab (a'.sewn D name))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (jump : x.jump = DisjointCoreBack.installed c.plan.jumps c.plan.jobs)
    (d : Bool) : DisjointCoreFront.Index x d (x.jump d) (GraphRows.body x (a'.restored x D name)) := by
  have tr := a'.tracks.lane d
  have rows : DisjointCoreFront.Index x d (x.jump d) a'.core := by
    rw [jump]
    unfold DisjointCoreFront.Index DisjointCoreFront.addr DisjointCoreFront.nodes
      DisjointCoreFront.tags DisjointCoreFront.path
    rw [replay.data.projection.lane,List.map_map,List.map_map,List.map_map]
    exact tr
  refine ⟨rows.toLayout,?_⟩
  intro n hn
  have mem : addr x d n ∈ x.all.map Loc.node := by
    obtain ⟨v,mv,e⟩ := List.mem_map.mp (node_mem (x:=x) (b:=d) hn)
    exact List.mem_map.mpr ⟨v,inAll mv,e⟩
  obtain ⟨off,free⟩ := node_free raw.unique_body mem
  have key : addr x d n ∈ x.bodyIds := by simp [Data.bodyIds,Data.ids,mem]
  have halo := outside_rim (win:=c.win) rim.1 rim.2.2.2.1
    (show addr x d n ≠ c.win.root from fun eq => raw.head_free (eq ▸ key)) off
  have keep := Hull.unaffected (h:=a'.core) halo
  rw [Hull.Window.body,Finmap.lookup_erase_ne halo.1] at keep
  have link : (a'.sewn D name).lookup _ = _ := keep.trans (rows.nodeRow n hn)
  have restored_ := (canonical_off (h:=a'.sewn D name) off).trans link
  rw [GraphRows.body,mapped_read _ key restored_,GraphRows.stripped,ite_eq_right off,rewind_off free]

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
