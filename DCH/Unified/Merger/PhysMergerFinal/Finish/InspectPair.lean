module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Inspect
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutAlloc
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
open BackPrep (Source routeRoutine route_runs)
open Retiring
open Stationary (Assessed)
variable {r : Fin bankSize → Word} {g : Heap}

section
variable {m n : ℕ} (empty : Fin m) (args : Fin n → Source m) (code : Routine n 10)

def stage : Routine (m+n) 10 := .seq (Fin.castAdd n empty)
  (routeRoutine empty (some ∘ args)) (RegisterMap.program code (Banks.right m n))

theorem stage_runs {r : Fin m → Word} (v : Fin n → Word) {t : Store n 10}
    (nil_ : r empty = .nil) {time peak : ℕ}
    (run : code.Runs ⟨Dock.data args r,g⟩ t time peak) :
    (stage empty args code).Runs (Banks.store r v g) (Banks.store r t.reg t.heap)
      (Dock.cost empty args + 1 + time) (max g.keys.card peak) :=
  Routine.seq_runs (Fin.castAdd n empty) (route_runs empty (some ∘ args) r v g nil_)
    (Banks.right_runs run)

end

abbrev Depth := bankSize + (8+8)
abbrev Pad := (16+16)+(16+16)
abbrev Room := Depth + Pad

def quietArgs : Fin (8+8) → Source bankSize := fun _ => .nil

def assess := stage nil quietArgs (.skip (8+8) 10)

def levy := Dock.cost nil quietArgs + 1 + 0
def checkedRegs (r : Fin bankSize → Word) (ls rs : Tip.Register) :=
  (Banks.store r (Banks.store ls rs (∅ : Heap)).reg (∅ : Heap)).reg

theorem assess_runs (r : Fin bankSize → Word) (t : Fin (8+8) → Word) (d : Saved job y r)
    (_sub : Contains job.ext g) (empty : y.reg (port 8) = .nil)
    (_old : SpineFront.HistoricalTips job.x I K b) (_edit : PerturbedEdit I K b p xs J G flip) :
    ∃ l h : Tip.Register, assess.Runs (Banks.store r t g) ⟨checkedRegs r l h,g⟩
      levy g.keys.card ∧ Assessed job false l ∧ Assessed job true h := by
  have e : r nil = .nil := (congrFun d.post _).trans empty
  let v : Tip.Register := fun _ => .nil
  have eq : Dock.data quietArgs r = (Banks.store v v g).reg := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (Banks.left_reg v v g j).symm
    exact (Banks.right_reg v v g j).symm
  have run : (Routine.skip (8+8) 10).Runs ⟨Dock.data quietArgs r,g⟩ (Banks.store v v g) 0 g.keys.card := by
    rw [eq]
    exact Routine.skip_runs _
  exact ⟨v,v,(stage_runs nil quietArgs _ t e run).mono le_rfl
    (max_le le_rfl le_rfl),⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

def ingress : Fin (16+16) → Source Depth :=
  Fin.addCases (m:=16) (n:=16)
    ![.copy (Fin.natAdd bankSize (Fin.castAdd 8 5)),.copy (Fin.natAdd bankSize (Fin.natAdd 8 5)),
      .nil,.nil,.nil,.nil,.nil,.nil,.nil,.copy (Fin.castAdd (8+8) (old (SpineFront.arg 31))),
      .nil,.nil,.nil,.nil,.nil,.nil]
    (fun _ => .nil)

def directions : Fin Pad → Source Depth :=
  Fin.addCases (m:=16+16) (n:=16+16) ingress ingress

def allocPair (b : Bool) := Banks.join (alloc b false) (alloc b true) 8
def quiet := Fin.castAdd (8+8) nil
def prepare (b : Bool) := stage quiet directions (allocPair b)
def pairPrice (b : Bool) := Dock.cost quiet directions + 1 + (allocTime b false + 1 + allocTime b true)

theorem ingress_eq (d : Saved job y r) (l h : Tip.Register) (g : Heap) :
    Dock.data ingress (checkedRegs r l h) = (answers root (l 5) (h 5) g).reg := by
  have top : r (old (SpineFront.arg 31)) = .ptr root :=
    (congrFun d.words _).trans job.post.saved.rootPtr
  funext i
  have a (i : Fin (8+8)) : checkedRegs r l h (Fin.natAdd bankSize i) =
      (Banks.store l h g).reg i := Banks.right_reg ..
  have b (i : Fin bankSize) : checkedRegs r l h (Fin.castAdd (8+8) i) = r i := Banks.left_reg ..
  fin_cases i <;> try rfl
  · exact (a (Fin.castAdd 8 5)).trans (Banks.left_reg ..)
  · exact (a (Fin.natAdd 8 5)).trans (Banks.right_reg ..)
  exact (b _).trans top

theorem twin_eq {A B : ℕ} (route : Fin B → Source A) (r : Fin A → Word) (g : Heap) :
    Dock.data (Fin.addCases (m:=B) (n:=B) route route) r =
      (Banks.store (Dock.data route r) (Dock.data route r) g).reg := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Dock.data,Fin.addCases_left,Fin.addCases_right]
  · exact (Banks.left_reg (Dock.data route r) (Dock.data route r) g _).symm
  exact (Banks.right_reg (Dock.data route r) (Dock.data route r) g _).symm

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
