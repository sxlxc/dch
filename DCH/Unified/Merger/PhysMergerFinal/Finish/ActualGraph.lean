module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TopHeader
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneCache
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookCutRows
import Mathlib.Tactic

/-! The proposed archive, shortcut and locator data have an actual physical representation on the committed heap. -/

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
variable {pre post : Bool → List SiteData} {vs : List Loc}

theorem Replayed.physical (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (search : Bridge.Searches job events div)
    (loss : ((x.cuts false ++ x.cuts true).flatMap Cut.ids ++ lostCuts q).Perm
      ((surviving job false ++ surviving job true).flatMap Cut.ids))
    (cuts : HeadCuts q x) (free : job.x.Unanchored) (vacant : x.Unanchored) :
    Raw x c.plan.hull.root (a'.installedTable tags) (a'.sewn D name) := by
  have core := a'.core_domain actual edit old search
  obtain ⟨uniq,keys⟩ := replay.inventory actual edit search loss
  have nd := (List.nodup_append.mp (List.nodup_append.mp uniq).1).1
  have covered (i) (m : i ∈ x.ids c.plan.hull.root) : i ∈ a'.core := by
    rw [←Finmap.mem_keys,core,←keys,List.mem_toFinset]
    exact List.mem_append_left _ m
  refine replay.raw actual edit old rim search loss core
    (replay.header actual edit old rim cuts (List.nodup_cons.mp nd).1 (covered _ List.mem_cons_self))
    (replay.raw_cache actual edit old free vacant rim nd ?_)
  intro i mi
  rw [←Finmap.mem_keys,a'.core_keys,Finmap.mem_keys]
  exact covered _ (List.mem_cons_of_mem _ mi)

open Assemble

theorem full_raw
    (replay : a'.Replayed (result q c a'.ids g pre post vs) (relabel q))
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b)
    (rim : IndexedHull.Updated job.x (result q c a'.ids g pre post vs) c.win D I J K G p u name)
    (search : Bridge.Searches job events div) (free : job.x.Unanchored) :
    Raw (result q c a'.ids g pre post vs) c.plan.hull.root (a'.installedTable (relabel q)) (a'.sewn D name) := by
  apply replay.physical actual edit old rim search (losses q c _ g pre post vs old) _ free Outlook.clean
  have sides {d} {z : Choice job d} {h' : Heap} (picked : Chosen q.selected.ls q.selected.rs h' z) :
      ((result q c a'.ids g pre post vs).cuts d).map Cut.addr =
        (z.left ++ z.right).map Cut.addr := by
    have pull := congrArg (List.map Prod.fst)
      (Outlook.ordered_cuts old q.selected.choice.lo q.selected.choice.hi picked g)
    rw [List.map_map,List.map_map] at pull
    exact pull
  exact ⟨sides q.selected.choice.west_,sides q.selected.choice.east_⟩
end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
