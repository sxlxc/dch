module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenComfort
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSupply
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskLimit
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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384

namespace Excursion
open EnclosedSpan SweepEdges
variable {g : Heap} {left right : Bool} {handle target_ : Word}

open Block.Opened
theorem limit_safe (a : Enclosed job mid)
    (ok : Accessible job left handle) (out : Recovered job left handle target_) :
    ∀ d i, startLimit b left a.left target_ d = .ptr i →
      ¬scalarTag job.ext i ∧ ∃ v ∈ job.data.lane d, v.addr = i := by
  intro d i hit
  unfold startLimit at hit
  split at hit
  · rename_i same
    subst d
    cases Word.ptr.inj hit
    exact ⟨Exposure.west a,_,a.west,rfl⟩
  rename_i ne
  split at hit
  · rename_i act
    have eq : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    subst d
    obtain ⟨v,mv,ph,safe⟩ := ok act
    obtain ⟨_,valid⟩ := (out act).exists
    obtain ⟨j,mj,out_,go,_⟩ := valid v mv ph
    cases Word.ptr.inj (out_.symm.trans hit)
    refine ⟨?_,j,mj,rfl⟩
    have floor := Exposure.walked (Border.physical (floor_support job) _) go ⟨v,mv,rfl,safe⟩
    rintro ⟨row,rd,scalar⟩
    apply floor
    obtain ⟨_,_,split⟩ := List.append_of_mem mj
    obtain ⟨q,lk,_⟩ := (Border.physical (floor_support job) _).links split
    cases Option.some.inj (rd.symm.trans (floor_inc job _ _ lk))
    exact ⟨_,lk,scalar⟩
  contradiction
end Excursion
end DCH.Unified.Merger.PhysMergerFinal.Finish
