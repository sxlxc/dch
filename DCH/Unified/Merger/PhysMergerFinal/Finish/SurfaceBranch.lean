module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceFinish
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedTiling
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedTiles
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveDisplay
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


open Set Historical Overlay GuardIndex PhysMergerStep

theorem Surface.closed_case (s : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (opt : Economy q) (closed : ClosedFaces job) :
    Predictable q c ∧ ∀ a' : Body q c, Nonempty (Settlement a' D (onHand M b) 1) := by
  have view (g : Heap) (ids : List ℕ) {base : Heap} (alloc : Alloc q c base ids)
      (rim : List Loc) {name : Name}
      (updated : IndexedHull.Updated job.x
        (result q c ids g (Outlook.side us) (Outlook.side vs) rim) c.win D I J K G p u name)
      (visible : ∀ᶠ t in levels, rim.map (Loc.eval t) = (painted t J G).visible) :
      Display (result q c ids g (Outlook.side us) (Outlook.side vs) rim) J G :=
    Assemble.display q c ids g _ _ rim alloc s.clean s.edit s.search s.guards updated.1 visible
      (tiles_closed q c ids g us vs rim alloc s.clean s.edit s.search cut closed)
  refine ⟨s.predictable (pre:=Outlook.side us) (post:=Outlook.side vs)
    (fun g ids alloc rim _ _ updated visible => view g ids alloc rim updated visible),?_⟩
  intro a'
  obtain ⟨rim,u',names,updated,visible⟩ := hull q c a'.ids a'.join.t.heap
    (Outlook.side us) (Outlook.side vs) s.edit D
  have sn := s.snapshot (a':=a') (view _ _ a'.alloc rim updated visible) names updated visible
  exact sn.finish_closed s cut opt closed (sn.slabTiling s cut closed)

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
