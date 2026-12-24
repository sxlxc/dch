module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RestoredRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteInstalled
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSewn
import Mathlib.Tactic

/-! The final hull splice, detachment and shortcut updates preserve archive records. -/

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


open DisjointCoreCreate GraphRows
variable {i : ℕ} {z : SiteData} (replay : a'.Replayed x tags)
  (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (search : Bridge.Searches job events div)
  (old : SpineFront.HistoricalTips job.x I K b) (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
  (raw : Raw x c.plan.hull.root (a'.installedTable tags) (a'.sewn D name))
include replay actual edit search old rim raw

theorem Replayed.archive_read (m : i ∈ x.both.flatMap SiteData.ids) :
    (a'.sewn D name).lookup i = a'.join.t.heap.lookup i := by
  obtain ⟨z,mz,mi⟩ := List.mem_flatMap.mp m
  have nd : (x.liveIds c.win.root (a'.installedTable tags)).Nodup := raw.nd
  obtain ⟨_,ne,off⟩ := site_protected nd mz mi
  have halo := outside_rim (win:=c.win) rim.1 rim.2.2.2.1 ne off
  have keep := Hull.unaffected (h:=a'.core) halo
  rw [Hull.Window.body,Finmap.lookup_erase_ne halo.1] at keep
  have live : i ∈ a'.core := by
    have hit := raw.live (i:=i) (List.mem_cons_of_mem _ (List.mem_append_right _ (site_key mz mi)))
    rwa [←Finmap.mem_keys,a'.core_keys,Finmap.mem_keys] at hit
  have skip := replay.no_limb actual edit search (site_key mz mi)
  have diff (fl : flip = true) : i ≠ u p := by
    obtain ⟨q,mq,e⟩ := List.mem_map.mp (c.read.pivot_in actual fl)
    obtain ⟨d,n⟩ := side_of_all mq
    rw [←e]
    intro eq
    exact skip d (limb_loc n (eq ▸ List.mem_cons_self))
  obtain ⟨l,r,lo,hi,eq⟩ := a'.shorten actual edit old
  refine keep.trans ((a'.core_read live).trans ?_)
  rw [eq,detached_off diff,hi.framed (skip _),lo.framed (skip _)]

theorem Replayed.current_sites (d) :
    ArchivePath.Both (a'.restored x D name) ((x.archive d).map SiteData.addr) ∧
    ∀ z ∈ x.archive d, Concrete (a'.restored x D name) z := by
  have nd : (x.liveIds root (a'.newTab tags)).Nodup := by
    exact Eq.mp (congrArg (fun i => (x.liveIds i (a'.newTab tags)).Nodup) c.read.rootAt) raw.nd
  have keep (i) (m : i ∈ x.both.flatMap SiteData.ids) :
      (a'.restored x D name).lookup i = a'.join.t.heap.lookup i := by
    obtain ⟨z,mz,mi⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,off⟩ := site_protected raw.nd mz mi
    exact (GraphRows.canonical_off off).trans (replay.archive_read actual edit search old rim raw m)
  constructor
  · apply Previous.transport (replay.archives actual edit search nd d)
    intro i mi
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mi
    exact Fields.of_eq (keep _ (site_key (Log.both mz) List.mem_cons_self))
  intro z mz
  exact (replay.installed_site actual edit search nd mz).move
    (fun _ m => keep _ (site_key (Log.both mz) m))

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
