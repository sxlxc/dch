module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ExitWords
public import DCH.Unified.Merger.PhysMergerFinal.Finish.HullWindow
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
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open BackPrep (Source storeReg)

def append {m n k : ℕ} (a : Fin m → Source k) (b : Fin n → Source k) :
    Fin (m+n) → Source k := Fin.addCases a b

theorem append_eq {m n k : ℕ} (a : Fin m → Source k) (b : Fin n → Source k)
    (r : Fin k → Word) : Dock.data (append a b) r =
    storeReg (Dock.data a r) (Dock.data b r) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [append,Dock.data,Fin.addCases_left,Fin.addCases_right]
  · exact (Banks.left_reg (Dock.data a r) (Dock.data b r) ∅ _).symm
  exact (Banks.right_reg (Dock.data a r) (Dock.data b r) ∅ _).symm

abbrev LogSize := (80+32)+4096

def origin (N : ℕ) (i : Fin WindowSize) := Fin.castAdd LogSize (Fin.castAdd N (Fin.castAdd 8 i))
def exteriorIx (N : ℕ) (i : Fin 8) := Fin.castAdd LogSize (Fin.castAdd N (Fin.natAdd WindowSize i))
def undoIx (N : ℕ) (i : Fin (80+32)) := Fin.natAdd (WindowSize+8+N) (Fin.castAdd 4096 i)
abbrev Space (N : ℕ) := WindowSize+8+N+LogSize

def journal (q : Routed r y events div initial final s a elapsed work) (i : Fin LogSize) : Word :=
  if h : i.val < N then q.output.reg (spare N ⟨i.val,h⟩) else .nil

def logWords (q : Routed r y events div initial final s a elapsed work) (i : Fin (80+32)) : Word :=
  if h : i.val < N then q.output.reg (spare N ⟨i.val,h⟩) else .nil

def signals (q : Routed r y events div initial final s a elapsed work)
    {M : ℕ} (v : Fin M → Word) : Fin (Space M) → Word :=
  storeReg (storeReg (storeReg q.packet (edges job)) v) (journal q)

variable {M : ℕ} (v : Fin M → Word)

@[simp] theorem earlier (i : Fin WindowSize) :
    signals q v (origin _ i) = q.packet i :=
  (Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.left_reg ..))

@[simp] theorem end_ (i : Fin 8) :
    signals q v (exteriorIx _ i) = edges job i :=
  (Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.right_reg ..))

@[simp] theorem undo_eq (i : Fin (80+32)) : signals q v (undoIx _ i) = logWords q i :=
  Banks.right_reg (storeReg (storeReg q.packet (edges job)) v) (journal q) ∅ (Fin.castAdd 4096 i)

def firstArg (M n : ℕ) (j : Fin n) : Fin n → Source (Space M) :=
  Function.update (fun _ => .nil) j (.copy (origin M (mainIx (port 0))))

theorem one_word (n : ℕ) (j : Fin n) :
    Dock.data (firstArg M n j) (signals q v) =
      Function.update (fun _ => .nil) j (headE (emitted events)) := by
  funext i
  by_cases m : i = j
  · simp [Dock.data,firstArg,m,Source.value,q.head]
  simp [Dock.data,firstArg,m,Source.value]

def outer (M : ℕ) (b d : Bool) : Fin 8 → Source (Space M) :=
  ![.copy (origin M (scanIx (if d = b then 3 else 2))),
    .copy (origin M (scanIx (if d = b then 6 else 5))),.nil,.nil,.nil,
    .copy (exteriorIx M (if d then 4 else 3)),.copy (origin M (argIx 31)),.nil]

def sta (q : Routed r y events div initial final s a elapsed work) := q.pass.result.sta
def revised (q : Routed r y events div initial final s a elapsed work) := q.pass.result.edit

def side (q : Routed r y events div initial final s a elapsed work) (d : Bool) :=
  segment job q.selected.items (sta q) (revised q) d

theorem outer_eq (d : Bool) :
    Dock.data (outer M b d) (signals q v) =
      BackPrep.segmentPorts (side q d) ((plainSide b d (sta q) (revised q)).map SiteData.addr) [] := by
  funext i
  fin_cases i
  · change signals q v (origin M (scanIx (if d = b then 3 else 2))) =
      front ((plainSide b d (sta q) (revised q)).map SiteData.addr)
    rw [earlier,q.stamp,plainSide]
    split <;> rfl
  · change signals q v (origin M (scanIx (if d = b then 6 else 5))) =
      optPtr ((plainSide b d (sta q) (revised q)).map SiteData.addr).getLast?
    rw [earlier,q.stamp,plainSide]
    split <;> rfl
  · rfl
  · rfl
  · rfl
  · cases d
    · exact end_ q v 3
    exact end_ q v 4
  · exact (earlier q v _).trans q.rootReg
  rfl

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
