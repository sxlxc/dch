module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginRetained
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationPinned
import Mathlib.Tactic

/-! The final origin slots are exact if their earlier values cited exactly the surviving records. -/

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
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Block.Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)


variable {placed : Heap} {u' : Name} {w : SpineBack.Window} {k : ℕ}
open IndexedHull (before_poke)
open DisjointCoreCreate.Incident (Read)
open SpineCore.Init.Ends

variable {a'} {v : Loc} {j : Fin 10}

theorem Replayed.trace (replay : a'.Replayed x tags) (mv : v ∈ x.all) (low : j.val < 6) :
    Through a'.run.stage.heap a'.join.t.heap (a'.newTab tags v).addr j
      (WritesAt v j (a'.fresh tags false ++ a'.fresh tags true)) := by
  obtain ⟨us,vs,done,heap⟩ := replay.written
  have input := replay.context.input replay.requests replay.data.bound (layout_full _ _)
  rw [heap]
  exact replay.context.through replay.unique input done mv low

theorem Replayed.origins (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : Graph x c.plan.hull.root base)
    (layout_ : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u')
    (logic : BareLogical x J G u')
    (carry : ∀ v ∈ x.all, ∀ d, Cites a'.run.stage.heap (a'.newTab tags v).addr v d
      (refresh tags (ctx.bg.stock false ++ ctx.bg.stock true))) :
    Origins.Exact x tab := by
  intro v mv d i
  have rd := replay.locators actual edit old graph layout_ ready rim v mv
  rw [replay.addresses actual edit old graph layout_ ready v mv] at rd
  have all (z) : z ∈ x.both ↔ z ∈ a'.fresh tags false ++ a'.fresh tags true ∨
      z ∈ refresh tags (ctx.bg.stock false ++ ctx.bg.stock true) := by
    rw [Data.both,replay.data.archive,replay.data.archive]
    simp only [refresh,fresh,List.map_append,List.mem_append]
    tauto
  have low : (oi d).val < 6 := by cases d <;> decide
  have one := (replay.trace mv low).cites all (Origins.unique_before graph logic d v)
    (carry _ mv d) (replay.context.pins.origin _ mv).live
  exact (cites_iff rd d).symm.trans (one i)

theorem Replayed.contacts (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : Graph x c.plan.hull.root base)
    (layout_ : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u') (mv : v ∈ x.all)
    {row : TieBookWrapper.Row} (lk : a'.run.base.lookup (a'.newTab tags v).addr = some row)
    (low : j.val < 4) : incidentRow (tab v) j = row j := by
  have rd := replay.locators actual edit old graph layout_ ready rim v mv
  rw [replay.addresses actual edit old graph layout_ ready v mv] at rd
  obtain ⟨r,now,eq⟩ := replay.coverage.read_contact (replay.context.pins.origin _ mv).edge
    a'.run.wash.edit low lk
  exact ((replay.trace mv (show j.val < 6 by omega)).contacts low rd now).trans eq

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
