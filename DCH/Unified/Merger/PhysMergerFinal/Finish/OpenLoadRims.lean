module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardCompact
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SupplyRun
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


def ends (sc : Margin.Scope job) : Fin 8 → Word :=
  ![.ptr root,front sc.r,.nil,front (ArchivePath.archives sc.data false),front (ArchivePath.archives sc.data true),
    front sc.r.tail,.nil,.nil]

def old (i : Fin 124) : Fin Compact := Fin.natAdd DeviceWidth i

def fromBoard : Fin 8 → Source Compact :=
  ![.copy (old 31),.copy (old 6),.nil,.nil,.nil,.nil,.nil,.nil]

def deadIx := Fin.castAdd 124 (Board.packet nilIx)

def collect : Routine (Compact + 8) 10 :=
  Mount.filled (Function.Embedding.refl _) deadIx fromBoard (loadEdges.toRoutine 2)

def toll := Dock.cost deadIx fromBoard + 1 + loadEdges.cost

variable (sc : Margin.Scope job) (device : Fin DeviceWidth → Word) (extra : Fin 8 → Word)

def current := storeReg device sc.recorded.reg

theorem input :
    Mount.values (Function.Embedding.refl _) fromBoard (current sc device) extra =
      ![.ptr root,front sc.r,.nil,.nil,.nil,.nil,.nil,.nil] := by
  funext i
  refine (Mount.values_get (Function.Embedding.refl _) fromBoard (current sc device) extra i).trans ?_
  fin_cases i
  · exact (Banks.right_reg device sc.recorded.reg ∅ _).trans sc.saved.rootPtr
  · exact (Banks.right_reg device sc.recorded.reg ∅ _).trans sc.saved.after
  all_goals rfl

theorem collect_runs (blank : device (Board.packet nilIx) = .nil)
    (sp : Split sc.recorded.heap sc.ext archive) :
    collect.Runs (Banks.store (current sc device) extra sc.recorded.heap)
      (Banks.store (current sc device) (ends sc) sc.recorded.heap) toll sc.recorded.size := by
  obtain ⟨row,rootRead,west,east⟩ := sc.cut.heads.2
  have use {i : ℕ} {v : TieBookWrapper.Row} (lk : sc.ext.lookup i = some v) :
      sc.recorded.heap.lookup i = some v := by
    rw [sp.eq]
    exact TieBookWrapper.leftRead lk
  have rd := use rootRead
  change row 4 = front (ArchivePath.archives sc.data false) at west
  change row 5 = front (ArchivePath.archives sc.data true) at east
  have ev : loadEdges.exec
      ⟨Mount.values (Function.Embedding.refl _) fromBoard (current sc device) extra,sc.recorded.heap⟩ =
      some ⟨ends sc,sc.recorded.heap⟩ := by
    rw [input]
    cases e : sc.r with
    | nil =>
      simp +decide [loadEdges,Step.exec,Store.put,rd,west,east,ends,e,front,optPtr]
      funext i;fin_cases i <;> rfl
    | cons i tail =>
      have path := sc.cut.path.1
      rw [e] at path
      obtain ⟨_,lk,next⟩ := path.head
      have lk' := use lk
      simp +decide [loadEdges,Step.exec,Store.put,rd,west,east,ends,e,front,optPtr,lk',next]
      funext j;fin_cases j <;> rfl
  have nil_ : current sc device deadIx = .nil :=
    (Banks.left_reg device sc.recorded.reg ∅ _).trans blank
  have run := Mount.filled_runs (Function.Embedding.refl _) deadIx fromBoard (loadEdges.toRoutine 2)
    nil_ (Step.sound loadEdges 2 ev).1
  exact run.mono le_rfl (max_le le_rfl le_rfl)

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
