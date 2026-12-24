module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReused
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSurvivors
import Mathlib.Tactic

/-! The sewn heap still contains the occupied caches of every surviving old locator. -/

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


theorem active_cache (actual : Built job) (mv : v ∈ job.x.all)
    (alive : v ≠ job.a.pivot ∨ flip = true) :
    ∃ z ∈ job.data.all, z.cache = v.cache := by
  by_cases ne : v ≠ job.a.pivot
  · exact ⟨_,remains job mv ne,rfl⟩
  rw [not_not] at ne
  subst v
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,_,_,guard,_,_⟩ := edited.audit
  obtain ⟨_,_,_,change⟩ := guard.slab
  rw [SpineFront.guardChange,ite_eq_left (alive.resolve_left (fun n => n rfl))] at change
  obtain ⟨_,_,_,_,_,eq,_⟩ := change
  obtain ⟨_,_,_,now⟩ := job.post.model.span
  rw [eq] at now
  refine ⟨SpineFront.single job.x job.a job.lo job.hi,inAll (b:=b) ?_,rfl⟩
  simp [now]

theorem Replayed.beforeErase (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name) :
    (∀ v ∈ job.x.all, (v ≠ job.a.pivot ∨ flip = true) → v.cache ∈ a'.sewn D name) ∧
      PinUndo.Original job (a'.sewn D name) := by
  constructor
  · intro v mv alive
    obtain ⟨z,mz,cache⟩ := active_cache actual mv alive
    have mem : DisjointCoreCreate.Relabel.loc tags z ∈ x.all := by
      rw [replay.data.projection.all];exact List.mem_map_of_mem mz
    obtain ⟨_,lk,_⟩ := raw.cache _ mem
    have live := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    rw [Window.clean,Wipe.keys,Finmap.mem_keys,replay.data.projection.cache _ mz,cache] at live
    exact live
  intro v mv ne row lk
  have m := remains job mv ne
  obtain ⟨d,md⟩ := Ticket.locate m
  obtain ⟨_,read,_⟩ := cache_fields job md
  obtain ⟨_,other,same⟩ := replay.sewn_cache actual edit old raw rim m ⟨_,read,rfl⟩
  cases Option.some.inj (other.symm.trans lk)
  exact .inr ⟨_,(job.post.cache _ mv ne).symm.trans read,same.symm⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
