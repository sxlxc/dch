module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceBefore
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceCharge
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


open Set SpineCore.Init
theorem cover {col : Columns} {l h : ℝ} {zs : List SiteData} (iv : SpineCore.Interval col l h zs)
    (ne : l < h) (wide : ∀ z ∈ zs, col.lo z < col.hi z) :
    ∀ t ∈ Icc l h, ∃ z ∈ zs, t ∈ Icc (col.lo z) (col.hi z) := by
  induction iv with
  | done => exact (lt_irrefl _ ne).elim
  | @step l h z zs eq tail ih =>
    intro t m
    by_cases lt : col.hi z < t
    · obtain ⟨y,my,hit⟩ := ih (lt.trans_le m.2) (fun _ i => wide _ (.tail _ i)) t ⟨lt.le,m.2⟩
      exact ⟨_,.tail _ my,hit⟩
    exact ⟨_,List.mem_cons_self,eq.symm ▸ m.1,le_of_not_gt lt⟩

theorem Snapshot.fills (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (bands : SlabTiling q (a'.currentData us vs rim) us vs) :
    Fills q (a'.currentData us vs rim) (slice q us vs).mid := by
  obtain ⟨_,logic⟩ := sn.graph s cut
  filter_upwards [bands,q.selected.passages,SpineBack.models_before logic] with t tiles runs model
  obtain ⟨first,pass,_⟩ := runs
  refine ⟨first,⟨pass⟩,cover (tiles first.pass.ctx.toSlab first.pass.frontRows)
    first.pass.ctx.fr.width ?_⟩
  intro z m
  exact model.shape.order.width _ (s.on_spine cut model (by simp [Slice.full,m]))

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
