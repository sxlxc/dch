module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceLedger
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSettlement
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

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open SpineCore.Init
variable {sites : Slice SiteData}

theorem Snapshot.charge (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (opt : Economy q) : FundedSweep q (a'.currentData us vs rim) 1 := by
  obtain ⟨live,logic⟩ := sn.graph s cut
  filter_upwards [logic.cert,q.selected.passages] with τ cert runs
  obtain ⟨first,d,_⟩ := runs
  obtain ⟨cost,marked⟩ := Accounting.book (pre:=Outlook.side us) (post:=Outlook.side vs)
    (rim:=rim) a' τ
  refine ⟨first,d,(Accounting.renew s d).trans marked.subset,?_⟩
  have fits : (a'.currentData us vs rim).reserve ≤ archiveReserve d.fresh :=
    (cost.trans (Selection.plain_reserve live.graph cert)).symm.trans_le (opt d)
  have le : 1 ≤ Traversal.available first (a'.currentData us vs rim) := by
    unfold Traversal.available Traversal.allowance units
    omega
  unfold MergerCharges.TreeBill
  rw [one_mul,add_comm 1]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ fits) le

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
