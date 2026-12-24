module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenComfort
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLaunch
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardRun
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
open EnclosedSpan.SweepEdges.SideRun
open EnclosedSpan.SweepEdges.SideRun.Board (Compact DeviceWidth)
open BackPrep (storeReg)
open FingerTree24Mut (Step)

def readSlot (left right : Bool) : Fin Block.Opened.Width :=
  Fin.natAdd 3072 (Fin.castAdd 8 (Fin.castAdd 124 (Board.tabs left right 2)))

def transfer {m n : ℕ} (k : Fin ((6+m)+n)) (left : Bool) : Routine ((6+m)+n) 10 :=
  .seq (Fin.castAdd n (Fin.castAdd m 5)) ((Step.copy k (Fin.castAdd n (Fin.castAdd m 1))).toRoutine
    (Fin.castAdd n (Fin.castAdd m 5))) (((back left).bank m).bank n)

def adapt (_b left right : Bool) : Routine Block.Opened.Width 10 :=
  transfer (m:=3066) (n:=Room) (readSlot left right) left

private theorem putReg {m n : ℕ} (x : Fin m → Word) (y : Fin n → Word)
    (i : Fin m) (v : Word) :
    Function.update (storeReg x y) (Fin.castAdd n i) v =
      storeReg (Function.update x i v) y := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [Function.update_apply,storeReg,Banks.left_reg,Fin.castAdd_inj]
  · intro k
    have ne : Fin.natAdd m k ≠ Fin.castAdd n i := by
      simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]
      omega
    rw [Function.update_of_ne ne]
    exact (Banks.right_reg x y ∅ _).trans (Banks.right_reg _ y ∅ _).symm

private theorem blankReg {m n : ℕ} :
    (fun _ : Fin (m+n) => Word.nil) =
      storeReg (fun _ : Fin m => Word.nil) (fun _ : Fin n => Word.nil) := by
  funext j
  exact Fin.addCases (fun i => (Banks.left_reg (fun _ : Fin m => .nil) (fun _ : Fin n => .nil) ∅ i).symm)
    (fun i => (Banks.right_reg (fun _ : Fin m => .nil) (fun _ : Fin n => .nil) ∅ i).symm) j

private theorem load {m n : ℕ} (tail : Fin n → Word) (k : Fin ((6+m)+n))
    (inc : Contains (floorHeap job) g)
    (at_ : storeReg (fun _ : Fin (6+m) => .nil) tail k = handle)
    (ok : Accessible job left handle) :
    ∃ pref : Fin (6+m) → Word, (transfer k left).Runs
      ⟨storeReg (fun _ => .nil) tail,g⟩ ⟨storeReg pref tail,g⟩ 580 g.keys.card ∧
      Recovered job left handle (pref (Fin.castAdd m 1)) := by
  let pad : Fin m → Word := fun _ => .nil
  let v : Store 6 10 := ⟨Function.update (fun _ => .nil) 1 handle,g⟩
  let st : Store ((6+m)+n) 10 := ⟨storeReg (fun _ => .nil) tail,g⟩
  let pin : Fin 6 → Fin ((6+m)+n) := fun i => Fin.castAdd n (Fin.castAdd m i)
  have ev : (Step.copy k (pin 1)).exec st = some ((v.extend pad).extend tail) := by
    change some (⟨Function.update (storeReg (fun _ : Fin (6+m) => .nil) tail) (pin 1)
      (storeReg (fun _ : Fin (6+m) => .nil) tail k),g⟩ : Store ((6+m)+n) 10) =
        some (⟨storeReg (storeReg v.reg pad) tail,g⟩ : Store ((6+m)+n) 10)
    rw [at_,show pin 1 = Fin.castAdd n (Fin.castAdd m (1 : Fin 6)) from rfl,putReg,
      blankReg (m:=6) (n:=m),putReg]
  obtain ⟨to_,run,eq,end_⟩ := back_runs inc v rfl rfl ok
  refine ⟨storeReg to_.reg pad,?_,?_⟩
  · have move := ((back left).bank m).bank_runs tail ((back left).bank_runs pad run)
    have first : ((Step.copy k (pin 1)).toRoutine (F:=10) (pin 5)).Runs st
        ((v.extend pad).extend tail) 1 v.size := (Step.sound _ _ ev).1
    have joined := Routine.seq_runs (pin 5) first move
    rw [max_self] at joined
    change (transfer k left).Runs st ⟨storeReg (storeReg to_.reg pad) tail,to_.heap⟩ 580 g.keys.card at joined
    rw [eq] at joined
    exact joined
  · have eq_ := Banks.left_reg to_.reg pad (∅ : Heap) 1
    rw [show storeReg to_.reg pad (Fin.castAdd m 1) = to_.reg 1 from eq_]
    exact end_

variable (sc : Margin.Scope job) (device : Fin DeviceWidth → Word)

private theorem read_eq :
    populated sc device (readSlot left right) = device (Board.tabs left right 2) := by
  exact (Banks.right_reg (fun _ : Fin 3072 => .nil) (storeReg (Block.Opened.current sc device) (ends sc)) ∅ (Fin.castAdd 8 (Fin.castAdd 124 (Board.tabs left right 2)))).trans
    ((Banks.left_reg (Block.Opened.current sc device) (ends sc) ∅ (Fin.castAdd 124 (Board.tabs left right 2))).trans
      (Banks.left_reg device sc.recorded.reg ∅ (Board.tabs left right 2)))

theorem adapt_runs (inc : Contains (floorHeap job) sc.recorded.heap)
    (ok : Accessible job left (device (Board.tabs left right 2))) :
    ∃ pref : Fin 3072 → Word,
      (adapt b left right).Runs ⟨populated sc device, sc.recorded.heap⟩
        ⟨storeReg pref (storeReg (Block.Opened.current sc device) (ends sc)),sc.recorded.heap⟩
        580 sc.recorded.size ∧
      Recovered job left (device (Board.tabs left right 2)) (pref 1) := by
  exact load (m:=3066) (storeReg (Block.Opened.current sc device) (ends sc))
    (readSlot left right) inc (read_eq sc device) ok

end Excursion
end DCH.Unified.Merger.PhysMergerFinal.Finish
