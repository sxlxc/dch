module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinSetUp
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginPins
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
  {ctx : Context q} {c : Records q ctx} {a' : Body q c}
  {tags : Links} {x : Data} {tab : IncidentTable}
  {base placed : Heap} {D : Directory} {u' : Name} {w : SpineBack.Window}
  {k n α γ m A' total : ℕ} {v : Fin M → Word}

open GraphRows


open PinCourse (Circuit Interval)
variable {pre post west east : List SiteData} {actL actR : Bool} {pins : Fin 6 → Word}

theorem pin_stored (old : Repair.Stored job (regs q ∘ Repair.serviceSlot)) :
    Repair.Stored job (pinNotes q pins) := by
  have same : pinNotes q pins ∘ Fin.castAdd 1024 = notes q ∘ Fin.castAdd 1024 := by
    funext i
    exact pinNotes_out _ _ _ (.inl (show i.val < 3074 by omega))
  rwa [notes_eq,Repair.Stored,←same] at old

theorem evidence_of_wings {name : Name}
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (a'.sewn D name))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (parts : Pieces x (GraphRows.body x (canonical x (a'.sewn D name))))
    (circuit : Circuit x (a'.sewn D name) w) (ord : Interval x w)
    (expand : Outlook.Expanded job ctx.bg.stock pre west east post actL actR)
    (ret : PinCourse.Wing.Retained job x w q.selected.ls q.selected.rs pre post west east)
    (keep : ∀ v, (DisjointCoreCreate.Relabel.loc (Excursion.tags q.selected.ls q.selected.rs) v).shortcut = v.shortcut)
    (covered : PinCourse.Wing.Covered job x w (west ++ east))
    (names : IndexedHull.Names x J G name)
    (prior : AtView D root I K u k h job.x p)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt)
    (fc : Predict q c a'.ids x tags) (geo : Body.Geometry job x tags ctx.bg)
    (perm : ∀ d, (History.plain x d).Perm (DisjointCoreCreate.Archive.ordinary (x.archive d)))
    (jump : x.jump = DisjointCoreBack.installed c.plan.jumps c.plan.jobs)
    (nil : ∀ d i dir, job.x.jump d i dir = none)
    (search : Bridge.Searches job events div) (track : MaskData job x (masked x (a'.sewn D name)))
    (mask : Repair.SafeMask x w (a'.sewn D name))
    (owners : OwnerPatch.Plan x tab (a'.sewn D name) w.band.mid
      (Repair.moreNotes (regs q ∘ Repair.serviceSlot)))
    (req : OpenPin.Request (Repair.tailNotes (pinNotes q pins)) west east)
    (input : Repair.Stored job (regs q ∘ Repair.serviceSlot)) :
    ∃ base placed, Evidence a' D x w base placed tab (Repair.triple flip) (pinNotes q pins) := by
  have replay := a'.replayed actual edit search fc
  have read : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)) := by rwa [ord.clean]
  rw [notes_eq,←pinNotes_more q pins] at owners
  have setup := replay.wingSetup actual edit old read rim parts circuit ord expand ret keep covered names
    prior packet fc geo perm jump nil search track mask _ owners (pin_stored input) req
  exact evidence_of_prepared actual edit old search fc geo rim raw.canonical parts setup

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
