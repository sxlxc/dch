module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Bundle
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

open BackPrep (Source)
open FingerTree24Mut (Step)
open ArchivePath (archives)

def exterior : Fin 8 → Source WindowSize :=
  ![.copy (argIx 31),.copy (argIx 6),.nil,.nil,.nil,.nil,.nil,.nil]

def loadEdges : Step 8 10 := .seq (.read 0 4 3) (.seq (.read 0 5 4)
  (.ifEq 1 2 .skip (.read 1 8 5)))

def edges (job : Work root I J K G u b flip p xs h f src out) : Fin 8 → Word :=
  ![.ptr root,front job.right,.nil,front (ArchivePath.archives job.data false),
    front (ArchivePath.archives job.data true),front job.right.tail,.nil,.nil]

namespace Routed

theorem rootReg : q.packet (argIx 31) = .ptr root :=
  (q.oldArg _).trans job.post.saved.rootPtr

theorem afterReg : q.packet (argIx 6) = front job.right :=
  (q.oldArg _).trans job.post.saved.after

theorem beforeReg : q.packet (argIx 7) = optPtr job.l.getLast? :=
  (q.oldArg _).trans job.post.saved.before

theorem head : q.packet (mainIx (port 0)) = headE (emitted events) :=
  (q.frontReg _).trans q.selected.batch.scrub.before.head

theorem nil_ : q.packet (mainIx (port 8)) = .nil :=
  (q.frontReg _).trans q.selected.batch.scrub.before.nil

theorem edgeInput : Dock.data exterior q.packet =
    ![Word.ptr root,front job.right,.nil,.nil,.nil,.nil,.nil,.nil] := by
  funext i;fin_cases i
  · exact q.rootReg
  · exact q.afterReg
  all_goals rfl

theorem edges_run : (loadEdges.toRoutine 2).Runs
    ⟨Dock.data exterior q.packet,q.output.heap⟩ ⟨edges job,q.output.heap⟩
    loadEdges.cost q.output.size := by
  obtain ⟨_,rd,west,east⟩ := q.archives
  have ev : loadEdges.exec ⟨Dock.data exterior q.packet,q.output.heap⟩ =
      some ⟨edges job,q.output.heap⟩ := by
    rw [q.edgeInput]
    cases e : job.right with
    | nil =>
      simp +decide [loadEdges,Step.exec,Store.put,rd,west,east,edges,e,front,optPtr]
      funext i;fin_cases i <;> rfl
    | cons i tail =>
      obtain ⟨_,lk,next⟩ := q.outside e
      simp +decide [loadEdges,Step.exec,Store.put,rd,west,east,edges,e,front,optPtr,lk,next]
      funext j;fin_cases j <;> rfl
  exact (Step.sound loadEdges 2 ev).1

end Routed
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
