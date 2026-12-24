module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SelectPair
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
variable {r : Fin bankSize → Word} {g : Heap} {ls rs : Tip.Register}
  {west : Choice job false} {east : Choice job true}

abbrev Pocket := (8+8) + Pad
abbrev Wipe := 16+16
abbrev Wide := Room + Wipe

def hands (d : Bool) (i : Fin 16) : Fin Room :=
  let j := Fin.castAdd 16 i
  Fin.natAdd Depth (if d then Fin.natAdd (16+16) j else Fin.castAdd (16+16) j)

def both : Fin Wipe → Source Room :=
  Fin.addCases (m:=16) (n:=16) (fun i => .copy (hands false i)) (fun i => .copy (hands true i))

def guard := Fin.castAdd Pad quiet
def clean := stage guard both scrubBoth
def cleanCost := Dock.cost guard both + 1

theorem both_eq (r : Fin bankSize → Word) (ls rs : Tip.Register) (g : Heap)
    (west : Choice job false) (east : Choice job true) :
    Dock.data both (selected r ls rs west east g).reg =
      (Banks.store west.fingers east.fingers g).reg := by
  have at_ (i : Fin Pad) : (selected r ls rs west east g).reg (Fin.natAdd Depth i) =
      padRegs west east i := Banks.right_reg ..
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [both,Dock.data,Fin.addCases_left,Source.value,hands,Bool.false_eq_true,
      ↓reduceIte,at_,padRegs,Banks.left_reg,Choice.registers]
  simp only [both,Dock.data,Fin.addCases_right,Source.value,hands,↓reduceIte,at_,padRegs,
    BackPrep.rightReg,Choice.registers,Banks.left_reg]

def dispatch (b : Bool) := Routine.seq (Fin.castAdd Wipe guard) ((selection b).bank Wipe) clean
def cost (b : Bool) := price b + 1 + (cleanCost + 17)

def slate (r : Fin bankSize → Word) (t : Fin (8+8) → Word) (v : Fin Pad → Word)
    (u : Fin Wipe → Word) (g : Heap) :=
  ((Banks.store r t g).extend v).extend u

def written (r : Fin bankSize → Word) (ls rs : Tip.Register) (west : Choice job false)
    (east : Choice job true) (t : Store Wipe 10) :=
  Banks.store (selected r ls rs west east t.heap).reg t.reg t.heap

theorem dispatch_runs {t : Fin (8+8) → Word} {v : Fin Pad → Word} {extraRegs : Fin Wipe → Word}
    {z : Store Wipe 10} (d : Saved job y r) (empty : y.reg (port 8) = .nil)
    (choice : Choices job g ls rs west east)
    (go : (selection b).Runs ((Banks.store r t g).extend v) (selected r ls rs west east g)
      (price b) g.keys.card)
    (run : scrubBoth.Runs (Banks.store west.fingers east.fingers g) z
      (scrubWork west east) g.keys.card) :
    (dispatch b).Runs (slate r t v extraRegs g) (written r ls rs west east z) (cost b) g.keys.card := by
  have clear : scrubBoth.Runs ⟨Dock.data both (selected r ls rs west east g).reg,g⟩
      z (scrubWork west east) g.keys.card := by
    rw [both_eq];exact run
  have nil_ : (selected r ls rs west east g).reg guard = .nil :=
    (Banks.left_reg ..).trans ((Banks.left_reg ..).trans ((congrFun d.post _).trans empty))
  have next := stage_runs guard both _ extraRegs nil_ clear
  have bound : scrubWork west east ≤ 17 := by
    have := choice.west_.single
    have := choice.east_.single
    unfold scrubWork;omega
  exact (Routine.seq_runs _ ((selection b).bank_runs extraRegs go) next).mono
    (by unfold cost cleanCost;omega) (max_le le_rfl (max_le le_rfl le_rfl))

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
