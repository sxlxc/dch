module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSetUp
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServiceNotes
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphEvidence
import Mathlib.Tactic

/-! The three service routines yield the complete publication witness on one shared register bank. -/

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

open DisjointCoreCreate.Relabel (Links)
variable {M : ℕ} {r : Frame (A M)}
  {q : Routed r y events div initial final s a elapsed work} {z : Lookup M}
  {c : Records q} {a' : Body q c}
  {tags : Links} {x : Data} {tab : IncidentTable}
  {base placed : Heap} {D : Directory} {u' : Name} {w : SpineBack.Window}
  {k n α γ m A' total : ℕ} {v : Fin M → Word}

open GraphRows


open PinCourse (Circuit Interval)
open Body (Covered SafeColumns)

theorem evidence_of_pins {name : Name}
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (a'.sewn D name))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (parts : Pieces x (GraphRows.body x (canonical x (a'.sewn D name))))
    (circuit : Circuit x (a'.sewn D name) w) (ord : Interval x w)
    (safe : ∀ᶠ t in levels, ∀ cols, SpineCore.Geometry t (painted t I K) job.x h cols →
      SafeColumns job x w t cols)
    (names : IndexedHull.Names x J G name)
    (prior : AtView D root I K u k h job.x p)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt)
    (fc : Predict q c a'.ids x tags) (geo : Body.Geometry job x tags)
    (perm : ∀ d, (History.plain x d).Perm (DisjointCoreCreate.Archive.ordinary (x.archive d)))
    (jump : x.jump = installed c.plan.jumps c.plan.jobs)
    (nil : ∀ d i dir, job.x.jump d i dir = none)
    (search : Bridge.Searches job events div) (track : MaskData job x (masked x (a'.sewn D name)))
    (mask : Repair.SafeMask x w (a'.sewn D name))
    (owners : OwnerPatch.Plan x tab (a'.sewn D name) w.band.mid
      (Repair.moreNotes (regs q ∘ Repair.serviceSlot)))
    (pins : Covered a' D name x w)
    (input : Repair.Stored job (regs q ∘ Repair.serviceSlot)) :
    ∃ base placed, Evidence a' D x w base placed tab (Repair.triple flip) := by
  have replay := a'.replayed actual edit search fc
  have read : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)) := by rwa [ord.clean]
  have setup := replay.setup actual edit old read rim parts circuit ord safe names prior packet fc
    geo perm jump nil search track mask pins _ owners input (by rw [notes_eq];rfl)
  exact evidence_of_prepared actual edit old search fc geo rim raw.canonical parts setup

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
