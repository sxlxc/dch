module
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

include exp rows input proofs sn

theorem pay (uniform : Uniform q l r' scope leading trailing fee)
    (opt : Economy q)
    (sw : w.sites = grouped) (parts : w.cuts = spans q)
    (clear : ∀ d, w.dirty d = [])
    (depart : ∀ᶠ τ in levels, ∀ f₁ : First a (middle r) elapsed τ,
      (departures a'.join.qs a'.join.rs).length ≤ 364 * available f₁ present) :
    OpenCharges q present (c.plan.units a'.join.qs a'.join.rs) (Selective.visits w)
      99000 (Board.rate + Board.padFee) fee := by
  obtain ⟨live,logic⟩ := exp.graph rows input proofs sn
  have graph := live.graph
  rw [show c.plan.hull.root = root from c.read.rootAt] at graph
  apply OpenSettlement.charges proofs.edit proofs.clean proofs.search opt graph logic a'.join depart
  filter_upwards [uniform.per,q.selected.passages] with τ step h
  obtain ⟨f₁,d,_⟩ := h
  obtain ⟨_,_,_,_,_,carry,paid⟩ := step f₁ d
  obtain ⟨west,east⟩ := wing_span_addr c parts
  have order : ctx.rows.Perm (revised q ++ (leading ++ trailing)) := by
    rw [rows,←List.append_assoc]
    exact List.perm_append_comm.append_right _
  have len := q.pass.result.weave.1.perm.length_eq
  have size : w.sites.mid.length = (sta q ++ ctx.rows).length := by
    rw [sw,rows]
    change ((leading ++ q.pass.result.fresh.map Prod.snd ++ trailing).map (Incident.site (relabel q))).length = _
    change _ = (sta q ++ revised q).length at len
    simp only [List.length_map,List.length_append] at len ⊢
    omega
  exact ⟨f₁,d,_,_,_,_,WingLedger.settlement a' sn.fc exp.outside
    (List.Perm.refl _) order carry (paid _) west east clear size⟩

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
