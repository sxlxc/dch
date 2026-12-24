module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRetained
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDepartures
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPlanned
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenEvidence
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

theorem issue (surface : OpenSurface D k q) (opt : Economy q)
    (served : Served q f₁ l r' scope device leading trailing fee)
    (uniform : Uniform q l r' scope leading trailing fee)
    (left : scope.l = us.map SiteData.addr) (right : scope.r = vs.map SiteData.addr)
    (sw : w.sites = grouped) (parts : w.cuts = spans q)
    (iv : PinCourse.Interval present w)
    (active : PinCourse.Exact present w J G)
    (limit : ∀ d i, w.limit d = .ptr i →
      ¬scalarTag job.ext i ∧ ∃ v ∈ job.data.lane d, v.addr = i)
    (start : Selective.Starts present w J G)
    (owners : OwnerPatch.Plan present a'.proposedTable (a'.sewn D name) w.band.mid
      (Repair.moreNotes (regs q ∘ Repair.serviceSlot))) :
    let P := indexed 99000 (Board.rate + Board.padFee + Before.price * (100 + 99000))
    ∃ u', ∃ pub : Before.Publication P D (P.pricing.balance I K job.x) 0
        (elapsed+1+(work+1+(q.time+1+fee))) job u' c.plan w,
      pub.run = a'.join ∧ pub.committed = a'.dst ∧ pub.recorded = scope.recorded ∧
        pub.outer = scope.ext ∧ pub.setup.code = Repair.triple flip ∧
        pub.setup.accepts (pinNotes q (device ∘ Board.tabs l r')) := by
  obtain ⟨_,logic⟩ := exp.graph rows input proofs sn
  have bound := a'.wing_departures_le proofs.built proofs.edit proofs.nil surface.words sn.fc logic
  have paid := exp.pay rows input proofs sn uniform opt sw parts iv.clear bound
  obtain ⟨base,placed,e⟩ := exp.evidence rows input proofs sn surface served sw parts iv active limit owners

  obtain ⟨west,east⟩ := wing_span_addr c parts
  have l₀ : w.left = scope.l := by
    rw [SpineBack.Window.left,sw,left]
    exact Indexing.refresh_addr _ _
  have r₀ : w.right = scope.r := by
    rw [SpineBack.Window.right,sw,right]
    exact Indexing.refresh_addr _ _
  have fresh : Extract.line ctx.archive w.fresh := by
    rw [SpineBack.Window.fresh,sw]
    exact (Indexing.refresh_addr (relabel q)
      (leading ++ q.pass.result.fresh.map Prod.snd ++ trailing)).symm ▸ input.inserted
  have plan := exp.planned rows sw (a':=a') (rim:=rim) (by rw [←sw];exact iv.order)
    proofs.clean proofs.edit
  exact e.openReserve (α:=99000) (γ:=Board.rate + Board.padFee) (m:=fee) (scope:=scope) proofs.built proofs.edit proofs.free proofs.nil (proofs.old b)
    proofs.search proofs.graph proofs.packet sn.fc sn.geo plan sn.clean start active.local
    (Outlook.perm_plain _) sn.jump l₀ r₀ fresh west east (by decide) paid

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
