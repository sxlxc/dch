module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLoadRims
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


abbrev Room := Compact + 8
abbrev Width := 3072 + Room

def empty (m : ℕ) : Fin m → Source (WindowSize+8) := fun _ => .nil

def initialArgs (i : Fin DeviceWidth) : Source (WindowSize+8) :=
  if h : ∃ j, Board.entry j = i then .copy (Fin.castAdd 8 h.choose) else .nil

def arguments : Fin Width → Source (WindowSize+8) :=
  append (empty 3072) (append (append initialArgs (empty 124)) (empty 8))

def launch (b left right : Bool) : Routine Width 10 :=
  RegisterMap.program
    (.seq (Fin.castAdd 8 deadIx) ((Board.mounted b left right).bank 8) collect)
    (Banks.right 3072 Room)

def populated (sc : Margin.Scope job) (device : Fin DeviceWidth → Word) :=
  storeReg (fun _ : Fin 3072 => .nil) (storeReg (current sc device) (ends sc))

variable {r : Frame (A Width)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Margin.Scope job) (device : Fin DeviceWidth → Word)

def seed := Dock.data initialArgs (callers q)

theorem seed_eq : seed q ∘ Board.packet = q.packet := by
  funext i
  have at_ : ∃ j, Board.entry j = Board.packet i := ⟨i,rfl⟩
  have eq : at_.choose = i := Board.entry.injective at_.choose_spec
  unfold seed Dock.data
  rw [Function.comp_apply,initialArgs,dite_eq_left at_,eq]
  exact Banks.left_reg q.packet (edges job) ∅ _

private theorem empty_eq (m) :
    Dock.data (empty m) (callers q) = (fun _ => .nil) := rfl

theorem start_eq :
    Dock.data arguments (callers q) =
      storeReg (fun _ : Fin 3072 => .nil)
        (storeReg (storeReg (seed q) (fun _ : Fin 124 => .nil)) (fun _ : Fin 8 => .nil)) := by
  rw [arguments,append_eq,append_eq,append_eq,empty_eq,empty_eq,empty_eq]
  rfl

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
