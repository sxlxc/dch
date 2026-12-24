module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenExtra
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenMargins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSurface
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAccount
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenMask
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinNotes
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardUniform
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenGateEnds
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRetile
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceWindow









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
set_option maxHeartbeats 220000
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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open GraphRows
variable {a' : Body q c} {name : Name}


variable {us left right vs leading trailing : List SiteData} {l r' : Bool}


open EnclosedSpan EnclosedSpan.SweepEdges EnclosedSpan.SweepEdges.SideRun
  EnclosedSpan.SweepEdges.SideRun.Board
open GuardWindow.Queue (departures)
open Traversal (available)

variable {scope : Margin.Scope job} {device : Fin DeviceWidth → Word} {fee : ℕ}

namespace Expanded

local notation "present" => a'.movingData us vs rim
local notation "grouped" => expandedSlice q us leading trailing vs

variable (exp : Expanded q ctx us scope.us scope.vs vs l r')
  (rows : ctx.rows = leading ++ revised q ++ trailing)
  (input : PathInputs q ctx us vs leading trailing)
  (proofs : Booked D k q ctx)
  (sn : Provisional a' D (a'.movingData us vs rim) name)

variable {f₁ : First a (middle r) elapsed τ}

include exp rows input proofs sn

theorem evidence
    (surface : OpenSurface D k q)
    (served : Served q f₁ l r' scope device leading trailing fee)
    (sw : w.sites = grouped) (parts : w.cuts = spans q)
    (iv : PinCourse.Interval present w)
    (active : PinCourse.Exact present w J G)
    (limit : ∀ d i, w.limit d = .ptr i →
      ¬scalarTag job.ext i ∧ ∃ v ∈ job.data.lane d, v.addr = i)
    (owners : OwnerPatch.Plan present a'.proposedTable (a'.sewn D name) w.band.mid
      (Repair.moreNotes (regs q ∘ Repair.serviceSlot))) :
    ∃ base placed, Evidence a' D present w base placed a'.proposedTable
      (Repair.triple flip) (pinNotes q (device ∘ Board.tabs l r')) := by
  obtain ⟨live,logic⟩ := exp.graph rows input proofs sn
  have ret : PinCourse.Wing.Retained job present w q.selected.ls q.selected.rs
      us vs scope.us scope.vs := by
    refine ⟨?_,by rw [sw];rfl,by rw [sw];rfl,fun _ => rfl⟩
    simpa only [List.append_assoc] using exp.outside.cut
  have same := Excursion.keep q.selected.choice.lo q.selected.choice.hi
  obtain ⟨track,mask⟩ := sn.safe_mask proofs live.graph logic parts iv.order limit
  have stable := exp.saved rows proofs.clean proofs.edit a'.alloc logic
  have cover := PinCourse.Wing.covered (exp.outside.exterior proofs.edit)
    same live.graph logic ret iv active stable
  exact evidence_of_wings proofs.built proofs.edit (proofs.old b) sn.raw sn.updated sn.parts
    (exp.circuit rows input proofs sn sw) iv exp.outside ret same cover
    sn.names proofs.graph proofs.packet sn.fc sn.geo (Outlook.perm_plain _)
    sn.jump proofs.nil proofs.search track mask owners (exp.request proofs.edit served)
    surface.pins

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
