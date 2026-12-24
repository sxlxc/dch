module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestClosed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutRevision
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

namespace Outlook
open Stationary (Assessed)
open Shorten (action revise reviseSide revised move)
open Tip (Register)
open Retiring (selected surviving)
variable {d e : Bool} {ls rs bank : Tip.Register}
  {c z : Cut} {x : Data} {i : ℕ}

theorem joint_side (m : c ∈ job.data.cuts d) (n : z ∈ job.data.cuts b) (eq : c.addr = z.addr) :
    d = b := by
  obtain ⟨_,_,_,live,_⟩ := (before job).physical
  obtain ⟨_,mc,ad,_⟩ := job.post.model.cuts _ _ m
  obtain ⟨_,mz,addr,_⟩ := job.post.model.cuts _ _ n
  apply SpineFront.cut_side live.graph (CutList.retained_mem.mp mc).1
  rw [←ad,eq,addr]
  exact List.mem_map_of_mem (CutList.retained_mem.mp mz).1

theorem excludes (_old : SpineFront.HistoricalTips job.x I K b)
    (_left : Assessed job false ls) (right : Assessed job true rs)
    (_hit : ls 0 = .ptr i) : rs 0 = .nil := by
  exact right.zero

theorem motion (a : Assessed job e bank) (_m : c ∈ job.data.cuts d)
    (hit : bank 5 = .ptr c.addr) :
    d = b ∧ bank 0 = .ptr c.addr ∧ bank 1 = bank 2 := by
  rw [a.nil] at hit
  contradiction

def scratch (a : Tip.Register) : Tip.Scratch := ⟨a,∅⟩

theorem safe (old : SpineFront.HistoricalTips job.x I K b)
    (left : Assessed job false ls) (right : Assessed job true rs)
    (m : c ∈ job.data.cuts d)
    (keep : reviseSide job.data b (scratch ls) (scratch rs) d c = some z) :
    Word.ptr c.addr ≠ ls 5 ∧ Word.ptr c.addr ≠ rs 5 := by
  simp only [reviseSide,revise,action,scratch] at keep
  constructor
  · intro hit
    obtain ⟨rfl,yes,no⟩ := motion left m hit.symm
    simp [yes,no] at keep
  intro hit
  obtain ⟨rfl,yes,no⟩ := motion right m hit.symm
  have off : ls 0 ≠ .ptr c.addr := fun h =>
    Word.noConfusion (yes.symm.trans (excludes old left right h))
  simp [yes,no,off] at keep

theorem action_addr {s : Tip.Scratch} (eq : action x b e s c = some z) :
    z.addr = c.addr ∧ z.left.cache = c.left.cache ∧ z.right.cache = c.right.cache := by
  unfold action at eq
  split at eq
  · contradiction
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  cases e <;> exact ⟨rfl,rfl,rfl⟩

theorem keep_addr (eq : reviseSide x b (scratch ls) (scratch rs) d c = some z) :
    z.addr = c.addr ∧ z.left.cache = c.left.cache ∧ z.right.cache = c.right.cache := by
  unfold reviseSide revise at eq
  split_ifs at eq <;> first | exact action_addr eq | cases eq;exact ⟨rfl,rfl,rfl⟩

end Outlook

end DCH.Unified.Merger.PhysMergerFinal.Finish
