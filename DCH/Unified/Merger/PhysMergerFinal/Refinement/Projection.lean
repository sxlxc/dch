module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Transit
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Program
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Launch (seekOnly selectTime regAt tableMem argReg Width StoreAt table)
open Probe (Count pos)
variable {i : Fin 24} {y₀ : StoreAt}

open Launch (Charge Paid refreshRate workspace)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Launch (End oldInner oldOuter edited family firstX lastX Found Holds index)
open Refresh (Origin Flank Ready Former Packet Parcel Task Clear)
open Set
variable {l rightEnd : End w τ} {j : Task w τ}
  {A B : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {X : ℝ}

open DisjointCoreBack
open Decode (Signal Traced Arrangement Retained Grouped)
open Refresh (SweepResult workJobs)
open GuardWindowBridge.Schedule (Event)
variable {outcome : WideMem} {divHeap : Heap} {ds : List Signal}
variable {rs : Results w τ} {pass : Pass a g rows τ outcome k}
  {es : List Reverse.Entry} {board : Fin Whole → Word}
open Interleave (Stored)


def pick : Fin (Whole + R_tp) ↪ Fin Slots where
  toFun i := ⟨if i.val < Whole then i.val else i.val+R_win, by
    have := i.isLt
    unfold Slots Wide Mixed.Sweep.N
    split <;> omega⟩
  inj' := by
    intro i j eq
    have h := congrArg Fin.val eq
    dsimp only at h
    apply Fin.ext
    split_ifs at h <;> omega

theorem pick_base (i : Fin Whole) :
    pick (Fin.castAdd R_tp i) = Fin.castAdd Wide i := by
  apply Fin.ext
  exact ite_eq_left i.isLt

theorem pick_bank (i : Fin R_tp) :
    pick (Fin.natAdd Whole i) = Banks.right Whole Wide
      (Fin.castAdd 1 (Fin.castAdd R_tp (Fin.castAdd R_tp
        (Fin.castAdd R_tp (Banks.right R_win R_tp i))))) := by
  apply Fin.ext
  change (if Whole+i.val < Whole then Whole+i.val else Whole+i.val+R_win) = Whole+(R_win+i.val)
  split <;> omega

def arena (s : RunMem) : Arena := RegisterMap.gather pick s

theorem Pass.arena (p : Pass a g rows τ outcome k) (board : Fin Whole → Word) :
    Refinement.arena (Banks.store board outcome.reg outcome.heap) = entering board p := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  change (Banks.store board outcome.reg outcome.heap).reg (pick i) =
    (Banks.store board p.result.reg outcome.heap).reg i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [pick_base,Banks.left_reg,Banks.left_reg]
  rw [pick_bank,Banks.right_reg]
  have eq := congrArg Store.reg p.output
  rw [eq]
  simp [mid,Mixed.Sweep.widen,Mixed.state,Banks.store,Store.extend,Banks.right]
  exact Fin.addCases_right ..

theorem stored_board (v : State) (regs : Register) (r : Report)
    (p : Pass a g rows τ outcome k) :
    Stored (entering (finish r regs v (roles b w.sites)).reg p) r (roles b w.sites) := by
  have eq : (entering (finish r regs v (roles b w.sites)).reg p).base.reg =
      (finish r regs v (roles b w.sites)).reg := funext fun i => Banks.left_reg ..
  constructor
  · exact funext fun i => (congrFun eq (raiseIndex (Fin.castAdd R_tp i))).trans
      ((Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.left_reg ..)))
  exact funext fun i => (congrFun eq (Banks.right _ _ i)).trans (Banks.right_reg ..)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
