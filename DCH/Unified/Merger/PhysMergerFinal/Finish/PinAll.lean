module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPartial
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSetUp
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCovered
import Mathlib.Tactic

/-! The surviving pins suffice after applying the undo log. -/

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


theorem Replayed.safe_pins (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (interval : Interval x w) (covered : PinCourse.Covered job x w) :
    (∀ᶠ t in levels, ∀ cols, SpineCore.Geometry t (painted t I K) job.x h cols →
      SafeColumns job x w t cols) ∧ Covered a' D name x w := by
  refine ⟨covered.mono fun _ ok _ geo => (ok _ geo).1,?_⟩
  intro g clear
  filter_upwards [job.post.links,covered] with t link cover
  obtain ⟨cols,past,_⟩ := link
  intro d P v mv e pos zone z mz where_
  exact replay.pins_partial actual edit old raw rim interval clear past mv
    ((cover cols past).2 d P v mv e pos zone z mz where_)

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
