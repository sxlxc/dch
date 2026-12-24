module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLaunch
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


namespace Block.Opened
open EnclosedSpan.SweepEdges.SideRun
open EnclosedSpan.SweepEdges.SideRun.Board (Compact DeviceWidth)
open WingChain
open BackPrep (Source storeReg)
open ArchivePath (archives)
open FingerTree24Mut (Step)


variable {r : Frame (3+N)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Margin.Scope job) (device : Fin DeviceWidth → Word) (pads : Fin 3072 → Word)
  (ctx : Context q) (left right : Bool)


def selectIx (i : Fin Width) : Fin (Space Width) :=
  Fin.castAdd LogSize (Fin.natAdd (WindowSize+8) i)

def portIx (i : Fin DeviceWidth) : Fin (Space Width) :=
  selectIx (Fin.natAdd 3072 (Fin.castAdd 8 (Fin.castAdd 124 i)))

def savedIx (i : Fin 124) : Fin (Space Width) :=
  selectIx (Fin.natAdd 3072 (Fin.castAdd 8 (old i)))

def edgeIx (i : Fin 8) : Fin (Space Width) :=
  selectIx (Fin.natAdd 3072 (Fin.natAdd Compact i))

def issued := storeReg pads (storeReg (current sc device) (ends sc))

def liveWords := signals q (issued sc device pads)

theorem select_eq (i : Fin Width) :
    liveWords q sc device pads (selectIx i) = issued sc device pads i :=
  (Banks.left_reg ..).trans (Banks.right_reg ..)

theorem port_eq (i : Fin DeviceWidth) :
    liveWords q sc device pads (portIx i) = device i :=
  (select_eq q sc device pads _).trans ((Banks.right_reg ..).trans
    ((Banks.left_reg ..).trans (Banks.left_reg ..)))

theorem saved_eq (i : Fin 124) :
    liveWords q sc device pads (savedIx i) = sc.recorded.reg i :=
  (select_eq q sc device pads _).trans ((Banks.right_reg ..).trans
    ((Banks.left_reg ..).trans (Banks.right_reg ..)))

theorem edge_eq (i : Fin 8) :
    liveWords q sc device pads (edgeIx i) = ends sc i :=
  (select_eq q sc device pads _).trans ((Banks.right_reg ..).trans (Banks.right_reg ..))

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
