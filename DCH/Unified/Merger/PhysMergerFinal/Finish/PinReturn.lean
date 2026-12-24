module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPortFrame
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinLive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPartial
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinService
import Mathlib.Tactic

/-! Remove obsolete column links, reconstruct the unmasked graph and provide the preconditions for the final selective pass. -/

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


open GraphRows
open PinCourse (Circuit)
variable {k : Heap} {key : ℕ} {rs : Fin 128 → Word}

theorem Replayed.active_member (replay : a'.Replayed x tags) (actual : Built job)
    (mv : v ∈ job.x.all) (survives : v ≠ job.a.pivot ∨ flip = true) :
    v.cache ∈ x.all.map Loc.cache := by
  obtain ⟨u,mu,eq⟩ := active_cache actual mv survives
  have step := replay.data.projection
  rw [step.all]
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem mu,(step.cache _ mu).trans eq⟩

theorem Replayed.frame_pins (replay : a'.Replayed x tags) (actual : Built job)
    {before : Heap} (a : PinUndo.Cleaned job before g) : PinsOnly x before g := by
  refine ⟨a.domain,a.same,?_⟩
  intro i off
  have skip : ∀ v ∈ job.x.all, (v ≠ job.a.pivot ∨ flip = true) → i ≠ v.cache := by
    intro v mv survives eq
    exact off (eq.symm ▸ replay.active_member actual mv survives)
  rw [a.off i (fun z mz ne => skip _ mz (.inl ne)),PinUndo.demote]
  split
  · rename_i flip
    obtain ⟨_,_,span,_⟩ := job.post.model.span
    have mp := inAll (x:=job.x) (b:=b) (v:=job.a.pivot) (by simp [span])
    exact updField_lookup_ne _ _ (mt Option.some.inj (skip _ mp (.inr flip)).symm)
  rfl

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
