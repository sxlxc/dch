module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCommit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOld
import Mathlib.Tactic

/-! Pin fields outside the clipped walk survive heap splitting and publication of the new hull. -/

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

private theorem cache_halo {win : Hull.Window} {data : TieBookWrapper.Data} {ps : List Point}
    (nd : (x.ids win.root).Nodup) (hull : x.hull ⊆ x.all) (trace : IndexedHull.Interval win data ps x)
    (mv : v ∈ x.all) : win.AwayFrom data ps v.cache := by
  have n : v.cache ∈ x.all.map Loc.cache := List.mem_map_of_mem mv
  have off : v.cache ≠ win.root := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (by simp [←eq,n])
  obtain ⟨l,r,eq⟩ := trace
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have no : v.cache ∉ x.hull.map Loc.addr :=
    fun m => nd.2.1.1.1.2.2 _ (List.map_subset _ hull m) _ n rfl
  rw [eq] at no
  simp only [List.mem_append,List.mem_cons,not_or] at no
  refine ⟨off,?_⟩
  intro e m
  have a : e.1 ∈ (win.edges data ps).map Prod.fst := List.mem_map_of_mem m
  have b : e.2 ∈ (win.edges data ps).map Prod.snd := List.mem_map_of_mem m
  rw [Hull.Window.edges,(Hull.ends ..).1] at a
  rw [Hull.Window.edges,(Hull.ends ..).2] at b
  constructor
  · intro q
    rw [← q] at a
    exact (List.mem_cons.mp a).elim no.2.1 no.2.2.1
  intro q
  rw [← q] at b
  exact (List.mem_append.mp b).elim no.2.2.1 (fun m => no.2.2.2.1 (List.mem_singleton.mp m))

abbrev sewn (a' : Body q c) (D : Directory) (name : Name) :=
  c.plan.hull.heap (values D J G name) (delivered I J p) a'.core

theorem to_cache (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name) (mv : v ∈ x.all) :
    (a'.sewn D name).lookup v.cache = a'.dst.lookup v.cache := by
  have halo := cache_halo raw.unique rim.1 rim.2.2.2.1 mv
  have keep := Hull.unaffected (h:=a'.core) halo
  rw [Hull.Window.body,Finmap.lookup_erase_ne halo.1] at keep
  obtain ⟨_,lk,_⟩ := raw.cache _ mv
  have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [Window.clean,Wipe.keys,Finmap.mem_keys] at m
  change (a'.sewn D name).lookup _ = _ at keep
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp m
  obtain ⟨_,sp,_⟩ := a'.tape
  exact rd.trans (sp.read (keep.symm.trans rd)).symm

theorem Replayed.sewn_cache (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (mv : v ∈ job.data.all) (start_ : Hull.Field job.ext v.cache 8 word) :
    Hull.Field (a'.sewn D name) v.cache 8 word := by
  have m : DisjointCoreCreate.Relabel.loc tags v ∈ x.all := by
    rw [replay.data.projection.all]
    exact List.mem_map_of_mem mv
  have keep := to_cache raw rim m
  rw [replay.data.projection.cache _ mv] at keep
  unfold Hull.Field
  rw [keep]
  exact replay.detach_cache actual edit old mv start_

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
