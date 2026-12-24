module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.InspectPair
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

namespace Block
open BackPrep (Source)
open Retiring
open Stationary (Assessed)
variable {r : Fin bankSize → Word} {g : Heap} {ls rs : Tip.Register}
  {west : Choice job false} {east : Choice job true}

def padRegs (w : Choice job false) (e : Choice job true) :=
  (Banks.store (w.registers ∅).reg (e.registers ∅).reg (∅ : Heap)).reg

theorem prepare_runs (d : Saved job y r) (sub : Contains job.ext g) (empty : y.reg (port 8) = .nil)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (left : Assessed job false ls) (right : Assessed job true rs) (v : Fin Pad → Word) :
    ∃ w : Choice job false, ∃ e : Choice job true, (prepare b).Runs
      (Banks.store (checkedRegs r ls rs) v g) (Banks.store (checkedRegs r ls rs) (padRegs w e) g)
      (pairPrice b) g.keys.card ∧ Chosen ls rs g w ∧ Chosen ls rs g e := by
  obtain ⟨w,l,wl⟩ := alloc_runs actual edit sub left right false
  obtain ⟨e,h,eh⟩ := alloc_runs actual edit sub left right true
  have run := Banks.runs 8 l h
  have args : Dock.data directions (checkedRegs r ls rs) =
      (Banks.store (answers root (ls 5) (rs 5) g).reg (answers root (ls 5) (rs 5) g).reg g).reg := by
    refine (twin_eq ingress (checkedRegs r ls rs) g).trans ?_
    rw [ingress_eq d ls rs g]
  have pair : (allocPair b).Runs ⟨Dock.data directions (checkedRegs r ls rs),g⟩
      ⟨padRegs w e,g⟩ (allocTime b false+1+allocTime b true) g.keys.card := by
    rw [args];exact run.mono le_rfl (max_le le_rfl le_rfl)
  have nil_ : checkedRegs r ls rs quiet = .nil :=
    (Banks.left_reg ..).trans ((congrFun d.post _).trans empty)
  exact ⟨_,_,(stage_runs quiet directions _ v nil_ pair).mono le_rfl (max_le le_rfl le_rfl),wl,eh⟩

def selection (b : Bool) : Routine Room 10 := .seq (Fin.castAdd Pad quiet)
  (assess.bank Pad) (prepare b)

def price (b : Bool) := levy + 1 + pairPrice b

def selected (r : Fin bankSize → Word) (l h : Tip.Register)
    (w : Choice job false) (e : Choice job true) (g : Heap) :=
  Banks.store (checkedRegs r l h) (padRegs w e) g

structure Choices (job : Work root I J K G u b flip p xs h f src out) (g : Heap)
    (ls rs : Tip.Register) (west : Choice job false) (east : Choice job true) : Prop where
  lo : Assessed job false ls
  hi : Assessed job true rs
  west_ : Chosen ls rs g west
  east_ : Chosen ls rs g east

theorem select_runs (d : Saved job y r) (sub : Contains job.ext g) (empty : y.reg (port 8) = .nil)
    (actual : Built job) (old : SpineFront.HistoricalTips job.x I K b) (edit : PerturbedEdit I K b p xs J G flip)
    (t : Fin (8+8) → Word) (v : Fin Pad → Word) :
    ∃ ls rs, ∃ w : Choice job false, ∃ e : Choice job true,
      (selection b).Runs ((Banks.store r t g).extend v) (selected r ls rs w e g)
        (price b) g.keys.card ∧ Choices job g ls rs w e := by
  obtain ⟨l,h,check,lo,hi⟩ := assess_runs r t d sub empty old edit
  obtain ⟨w,e,alloc,left,right⟩ := prepare_runs d sub empty actual edit lo hi v
  exact ⟨_,_,_,_,(Routine.seq_runs _ (assess.bank_runs v check) alloc).mono le_rfl
    (max_le le_rfl le_rfl),lo,hi,left,right⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
