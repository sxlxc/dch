module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Proposal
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

namespace Cleared
open Block
open Retiring
variable {r : Block.Frame (3+N)}
  {q : Routed r y events div initial final s a elapsed work}

open BackPrep (Source storeReg)
variable {M : ℕ} (v : Fin M → Word)

open BackPrep (FreshSites)
open WireToBack
open BackChain (BackChainWidth)

open SpineFront.Lineage TaggedLane
open PointerBridgeSearch

theorem owned {x : Data} {j : Bypasses} (nil : ∀ d i dir, j d i dir = none) :
    Owned x j := by
  intro d i dir k hit
  change j d i dir = some k at hit
  rw [nil] at hit
  contradiction

theorem after (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (nil : ∀ d i dir, job.x.jump d i dir = none) :
    ∀ d i dir, scopedLinks job.data d i dir = none := by
  intro d i dir
  unfold scopedLinks
  split
  next hi =>
    have tag := job.post.tagged d
    cases arc : job.data.jump d i dir with
    | none => rfl
    | some j =>
      obtain ⟨raw,y,out,lanes,_⟩ := actual
      have m : i < (job.data.lane d).length := by simpa [path_length,nodes] using hi
      have mem : (job.data.lane d)[i] ∈ raw.lane d := by rw [←lanes];exact List.getElem_mem _
      have valid := SpineFront.Lineage.safe out.toOwnerEdit edit mem
      have lk := tag.nodeRow i hi
      change job.ext.lookup (addr job.data d i) = _ at lk
      rw [show addr job.data d i = _ from at_node m] at lk
      have key : linkWord (addr job.data d) (job.data.jump d i dir) =
          .ptr (addr job.data d j) := by rw [arc,linkWord]
      obtain ⟨_,_,_,_,_,_,l,k,e⟩ := valid _ lk dir _ (by cases dir <;> exact key)
      rw [nil] at e
      contradiction
  rfl

theorem plan_none {ctx : Context q} (c : Records q ctx) (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (nil : ∀ d i dir, job.x.jump d i dir = none) :
    ∀ d i dir, c.plan.jumps d i dir = none :=
  after actual edit nil

end Cleared

end DCH.Unified.Merger.PhysMergerFinal.Finish
