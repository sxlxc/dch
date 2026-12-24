module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TempSolve
import Mathlib.Tactic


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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open TaggedLane
variable {words : Cost.Words} {patched : Heap} {jump : Bypasses}

open Bridge (retarget Solution Located)
variable {pick : Event → Update.Query} {es : List Event}


def useQueries (pick : Event → Update.Query) (es : List Event) :=
  es.map fun e => retarget e (pick e)

theorem same_slots (pick : Event → Update.Query) (es : List Event) :
    (useQueries pick es).map Event.slot = es.map Event.slot := by
  rw [useQueries,List.map_map]
  rfl

theorem same_dividers (sep : ∀ e ∈ es, (pick e).sep = e.query.sep) :
    dividers (useQueries pick es) = dividers es := by
  rw [dividers,dividers,useQueries,List.map_map]
  exact List.map_congr_left sep

theorem same_rows (sep : ∀ e ∈ es, (pick e).sep = e.query.sep)
    (rows : QueueRows h es) : QueueRows h (useQueries pick es) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    refine ⟨rows.1,?_,?_,ih (fun _ m => sep _ (.tail _ m)) rows.2.2.2⟩
    · change e.row 2 = .ptr (pick e).sep;rw [sep _ List.mem_cons_self]; exact rows.2.1
    change e.row 3 = headE (useQueries pick es)
    rw [headE,same_slots];exact rows.2.2.1

theorem same_assignments (sep : ∀ e ∈ es, (pick e).sep = e.query.sep)
    (hit : ∀ e ∈ es, contacts (retarget e (pick e)) = contacts e)
    (data : Assignments x h jobs es) : Assignments x h jobs (useQueries pick es) := by
  induction es generalizing jobs with
  | nil => exact data
  | cons e es ih =>
    cases jobs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨c,t⟩ := data
      exact ⟨⟨c.box.trans (sep _ List.mem_cons_self).symm,(hit _ List.mem_cons_self).trans c.pair,
        c.west,c.east,c.link,c.header,c.vacant,c.alone,c.outside,c.ports⟩,ih
        (fun _ m => sep _ (.tail _ m)) (fun _ m => hit _ (.tail _ m)) t⟩

theorem same_wire (sep : ∀ e ∈ es, (pick e).sep = e.query.sep)
    (hit : ∀ e ∈ es, contacts (retarget e (pick e)) = contacts e)
    (old : Wiring x h es jobs) : Wiring x h (useQueries pick es) jobs := by
  refine ⟨old.unique,old.boxes,?_,?_,same_assignments sep hit old.assignments,?_⟩
  · rw [same_slots,same_dividers sep];exact old.apart
  · rw [same_slots,same_dividers sep];exact old.free
  rw [same_slots,same_dividers sep];exact old.indexed

theorem Temp.resolved (_tmp : Temp job finalHeap words patched jump)
    (ok : ∀ e ∈ es, Solution (queuePhy patched div job.ext) J.points e (pick e))
    (hits : ∀ e ∈ es, contacts (retarget e (pick e)) = contacts e)
    (loc : ∀ e ∈ es, ∀ᶠ τ in levels, Located job.data (retarget e (pick e)) τ) :
    Cost.Resolved job.data patched (queuePhy patched div job.ext) es (useQueries pick es) := by
  refine ⟨?_,?_,?_⟩
  · induction es with
    | nil => exact .nil
    | cons e es ih =>
      have cur := ok e List.mem_cons_self
      exact .cons ⟨rfl,rfl,cur.2.1,cur.1,hits e List.mem_cons_self⟩
        (ih (fun _ m => ok _ (.tail _ m)) (fun _ m => hits _ (.tail _ m)) (fun _ m => loc _ (.tail _ m)))
  · intro v m
    obtain ⟨d,md⟩ := Ticket.locate m
    obtain ⟨_,rd,_⟩ := node_info md
    exact phy_at (Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some rd)))
  intro e m
  obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨base,vld⟩,clip⟩ := (ok v n).2.2
  exact ⟨⟨base,J.points,vld⟩,clip,loc v n⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
