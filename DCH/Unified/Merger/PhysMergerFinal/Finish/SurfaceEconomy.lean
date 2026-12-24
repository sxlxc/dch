module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSlice
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedBill
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LedgerArchive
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

def Economy (q : Routed r y events div initial final s a elapsed work) :=
  ∀ {t} {first : First a (middle r) elapsed t}
    (d : Passage first s y events div initial final work),
    archiveReserve q.pass.fresh ≤ archiveReserve d.fresh

theorem cheapest (q : Routed r y events div initial final s a elapsed work)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Bridge.Searches job events div) :
    ∃ q' : Routed r y events div initial final s a elapsed work, Economy q' ∧
      q'.output = q.output ∧ q'.time = q.time := by
  let possible (n : ℕ) := ∃ (t : Params) (first : First a (middle r) elapsed t)
    (d : Passage first s y events div initial final work), archiveReserve d.fresh = n
  have exists_ : ∃ n, possible n := ⟨_,q.atLevel,q.picked,q.pass,rfl⟩
  obtain ⟨t,first,d,eq⟩ := Nat.find_spec exists_
  let q' : Routed r y events div initial final s a elapsed work := ⟨t,first,d,q.selected⟩
  have same := q.same_feeds d edit search
  refine ⟨q',?_,?_,?_⟩
  · intro τ f e
    exact eq.trans_le (Nat.find_min' exists_ ⟨τ,f,e,rfl⟩)
  · unfold Routed.output
    rw [same]
  unfold Routed.time
  rw [same]

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
