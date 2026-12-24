module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinEraseRun
import Mathlib.Tactic

/-! When a hull vertex is demoted it still owns its cache. Clear the pivot pin before erasing saved neighbours. -/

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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000


open FingerTree24Mut (Step)

def demote (job : Work root I J K G u b flip p xs h f src out) (before : Heap) :=
  if flip then updField before (some job.a.pivot.cache) 8 .nil else before

theorem demote_keys (job : Work root I J K G u b flip p xs h f src out) (before : Heap) :
    (demote job before).keys = before.keys := by
  rw [demote];split
  · exact updField_keys ..
  rfl

structure Cleaned (job : Work root I J K G u b flip p xs h f src out) (before g : Heap) : Prop
    extends Erased job (demote job before) g

theorem Original.demote (orig : Original job before) : Original job (PinUndo.demote job before) := by
  intro v mv ne row lk
  rw [PinUndo.demote] at lk
  split at lk
  · by_cases eq : v.cache = job.a.pivot.cache
    · rw [eq] at lk
      cases rd : before.lookup job.a.pivot.cache with
      | none => simp [updField,rd] at lk
      | some old =>
        rw [updField_lookup_self _ _ rd] at lk
        cases Option.some.inj lk
        exact .inl (Function.update_self ..)
    rw [updField_lookup_ne _ _ (by simp [Ne.symm eq])] at lk
    exact orig _ mv ne _ lk
  exact orig _ mv ne _ lk

def dropStep (flip : Bool) : Try :=
  .seq (.clear 0) (if flip then .write (west 4) 8 0 else .skip)

def clean (flip : Bool) : Scrub := .seq 0 ((dropStep flip).toRoutine 0) (loop targets bothSamples)

theorem clean_precise (a : Saved job m.reg)
    (avail : ∀ v ∈ job.x.all, (v ≠ job.a.pivot ∨ flip = true) → v.cache ∈ m.heap)
    :
    ∃ n, (clean flip).Runs m n 167111 m.size ∧
      Replay m.reg bothSamples targets (demote job m.heap) n.heap := by
  let y : Reader := ⟨Function.update m.reg 0 .nil,demote job m.heap⟩
  have ev : (dropStep flip).exec m = some y := by
    cases flip
    · rfl
    have ptr : m.reg (west 4) = .ptr job.a.pivot.cache := a.first.1
    obtain ⟨_,_,span,_⟩ := job.post.model.span
    have mv : job.a.pivot ∈ job.x.lane b := by simp [span]
    obtain ⟨r,read⟩ := Finmap.mem_iff.mp (avail _ (inAll mv) (.inr rfl))
    have off : west 4 ≠ 0 := by decide
    simp [dropStep,Step.exec,y,Store.put,off,ptr,read,demote,updField]
  have zero : y.reg 0 = .nil := by simp [y]
  have safe : Same y m.reg := fun _ ne _ => Function.update_of_ne ne ..
  have live : Available y.heap m.reg bothSamples := by
    apply a.available
    intro v mv ne
    change v.cache ∈ demote job m.heap
    rw [←Finmap.mem_keys,demote_keys,Finmap.mem_keys]
    exact avail _ mv (.inl ne)
  obtain ⟨_,go,res⟩ := loop_runs zero safe far away live
  have empty : (dropStep flip).allocs = 0 := by cases flip <;> rfl
  have cost : (dropStep flip).cost ≤ 4 := by cases flip <;> decide
  have begin_ := (Step.sound _ 0 ev).1
  rw [empty] at begin_
  have cap : y.size ≤ m.size := begin_.output_size
  refine ⟨_,(Routine.seq_runs 0 begin_ go).mono ?_ (max_le le_rfl cap),
    res⟩
  have bound := eraseCost_eq
  unfold eraseCost at bound
  omega

theorem clean_runs (a : Saved job m.reg) (edit : PerturbedEdit I K b p xs J G flip)
    (avail : ∀ v ∈ job.x.all, (v ≠ job.a.pivot ∨ flip = true) → v.cache ∈ m.heap)
    (orig : Original job m.heap) :
    ∃ n, (clean flip).Runs m n 167111 m.size ∧ Cleaned job m.heap n.heap := by
  obtain ⟨t,go,res⟩ := clean_precise a avail
  exact ⟨_,go,⟨a.erases (a.complete edit) orig.demote res⟩⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
