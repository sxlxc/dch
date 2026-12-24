module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginRotate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFloor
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

namespace Margin
open Block
variable {r : Block.Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

theorem base_eq : q.selected.base = job.ext := by
  have empty (d : Bool) : Retiring.toRetire b d q.selected.ls q.selected.rs = [] := by
    simp [Retiring.toRetire,Tip.picked,q.selected.choice.lo.nil,q.selected.choice.hi.nil]
  have left := q.selected.choice.west_.idle (empty false)
  have right := q.selected.choice.east_.idle (empty true)
  apply Finmap.ext_lookup
  intro i
  exact q.selected.batch.scrub.batch.away
    (by simp [left,Retiring.Choice.idle]) (by simp [right,Retiring.Choice.idle])

def rest (events : List Event) (div f : Heap) :=
  div ∪ (CrossingWire.eventHeap (emitted events) ∪ f)

theorem original (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) :
    Split q.output.heap q.selected.archive (job.ext ∪ rest events div f) ∧
    job.ext.Disjoint (rest events div f) ∧
    q.selected.archive.keys = ((sta q ++ revised q).flatMap SiteData.ids).toFinset := by
  have a := q.selected.batch.scrub.after_
  have input := q.selected.batch.input
  rw [base_eq q] at a input
  have sp : Split q.output.heap div
      (CrossingWire.eventHeap (emitted events) ∪ (q.selected.archive ∪ (job.ext ∪ f))) :=
    ⟨a.eq,input.dividersSeparate⟩
  obtain ⟨first,second⟩ := rotate sp a.separate a.blocks job.post.disjoint
  obtain ⟨g,part,eq,_,_⟩ := archives edit search q.geo q.pass
  rw [heap_eq] at part
  obtain rfl := same_right part q.parts
  exact ⟨first,second,eq⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
