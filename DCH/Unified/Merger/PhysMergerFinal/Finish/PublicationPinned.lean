module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationAddress
import Mathlib.Tactic

/-! Recover the incident records unchanged from the post-splice heap, using disjointness of limb and table allocations. -/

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


variable {placed : Heap} {u' : Name} {w : SpineBack.Window} {k : ℕ}
open IndexedHull (before_poke)
open DisjointCoreCreate.Incident (Read)
open SpineCore.Init.Ends

private theorem away {win : Hull.Window} {data : TieBookWrapper.Data} {ps : List Point}
    (graph : FrameRows x win.root base) (trace : IndexedHull.Interval win data ps x)
    {i : ℕ} (other : i ≠ win.root) (off : i ∉ x.all.map Loc.addr) :
    win.AwayFrom data ps i := by
  obtain ⟨l,r,eq⟩ := trace
  have no : i ∉ x.hull.map Loc.addr := fun m => off (List.map_subset _ graph.hull m)
  rw [eq] at no
  simp only [List.mem_append,List.mem_cons,not_or] at no
  refine ⟨other,?_⟩
  intro e m
  have a : e.1 ∈ (win.edges data ps).map Prod.fst := List.mem_map_of_mem m
  have b : e.2 ∈ (win.edges data ps).map Prod.snd := List.mem_map_of_mem m
  rw [Hull.Window.edges,(Hull.ends ..).1] at a
  rw [Hull.Window.edges,(Hull.ends ..).2] at b
  constructor
  · rintro rfl
    exact (List.mem_cons.mp a).elim no.2.1 no.2.2.1
  rintro rfl
  exact (List.mem_append.mp b).elim no.2.2.1 (fun m => no.2.2.2.1 (List.mem_singleton.mp m))

variable {a'}

theorem Replayed.locators_frame (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : FrameRows x c.plan.hull.root base)
    (layout : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u') :
    ∀ v ∈ x.all, a'.join.t.heap.lookup (tab v).addr = some (incidentRow (tab v)) := by
  intro v mv
  let i := (tab v).addr
  have free : i ∉ x.ids c.win.root := by
    have n := layout.fresh _ (List.mem_toFinset.mpr mv)
    rwa [← Finmap.mem_keys,graph.cover,List.mem_toFinset] at n
  have lm : i ∉ x.all.map Loc.cache := by
    intro m
    exact free (by simp [Data.ids,m])
  have away_ : i ∉ Extract.area x := by
    intro m
    simp only [Extract.area,List.mem_append] at m
    apply free
    simp only [Data.ids,List.mem_append,List.mem_cons]
    tauto
  obtain ⟨_,mask,_,off⟩ := id ready
  have halo := away (win:=c.win) graph rim.2.2.2.1
    (show i ≠ c.win.root by intro e; exact free (e ▸ List.mem_cons_self))
    (fun m => free (by simp [Data.ids,m]))
  have keep := Hull.unaffected (h:=a'.core) halo
  rw [Hull.Window.body,Finmap.lookup_erase_ne halo.1] at keep
  have main : a'.core.lookup i = some (incidentRow (tab v)) := by
    refine keep.symm.trans ((off _ lm (fun m => free (by simp [Data.ids,m]))).symm.trans ((SpineBack.unmasked mask away_).trans ?_))
    exact layout.rows _ (List.mem_toFinset.mpr mv)
  obtain ⟨_,sp,_⟩ := a'.tape
  have dst := sp.read main
  have skip (d : Bool) : i ∉ limbs job d := by
    have next := replay.addresses_frame actual edit old graph layout ready _ mv
    have pr := replay.data.projection
    rw [pr.all] at mv
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mv
    unfold newTab at next
    rw [pr.mapped_eq _ mq] at next
    exact fun m => table_away actual edit a'.loc m _ mq next.symm
  have diff (fl : flip = true) : i ≠ u p := by
    obtain ⟨q,mq,e⟩ := List.mem_map.mp (c.read.pivot_in actual fl)
    obtain ⟨d,n⟩ := side_of_all mq
    rw [←e]
    intro eq
    exact skip d (limb_loc n (eq ▸ List.mem_cons_self))
  obtain ⟨l,r,lo,hi,eq⟩ := a'.shorten actual edit old
  rw [eq,detached_off diff,hi.framed (skip _),lo.framed (skip _)] at dst
  exact dst

theorem Replayed.locators (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : Graph x c.plan.hull.root base)
    (layout : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u') :
    ∀ v ∈ x.all, a'.join.t.heap.lookup (tab v).addr = some (incidentRow (tab v)) :=
  replay.locators_frame actual edit old (.of_graph graph) layout ready rim

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
