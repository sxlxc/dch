module

public import DCH.Hull.ChartSlotGrovePointerFinish
public import DCH.Merger.Machine.ScanPivotNativeInit
import Mathlib.Tactic

/-! A ten-register pass initializes both incoming links and the stable public thread, with no scratch rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Local}
    {m : Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}

open Compact.Init (first second wide shrink_wide)

def setLinks : Routine 10 9 :=
  .seq 0 (narrow first threadStart) (narrow second placeIncoming)

theorem fit_thread : Fits first threadStart := by unfold Fits;decide +kernel
theorem fit_marks : Fits second placeIncoming := by unfold Fits;decide +kernel

theorem setLinks_runs (s : Local)
    (owns : Membership s.heap I loc) (nd : (I.visible.map loc).Nodup)
    (live : ∀a∈I.visible.map loc,a∈s.heap.keys)
    (ns : Pointers s.heap (s.reg 2) ids (I.visible.map loc))
    (apart : ids.Disjoint (I.visible.map loc)) :
    ∃u,setLinks.Runs s u (36*I.visible.length+45) s.size ∧
      u.heap=publicFields s.heap I loc ∧ Incoming u.heap I loc ∧
      Doubly u.heap (I.visible.map loc) ∧
      ∀q∈I.visible,FingerTree.Code.read u.heap (loc q) 2=some (.ptr (loc q)) := by
  let a := wide first s
  obtain ⟨t,link,heap,ns'⟩ := thread_first a ns live apart
  have early := Compact.runs first _ fit_thread link
  change (narrow first threadStart).Runs (select first (wide first s)) _ _ _ at early
  rw [shrink_wide,List.length_map] at early
  let b := wide second (select first t)
  obtain ⟨u,mark_,fields,bridges,links,active⟩ := thread_second I loc b owns nd live heap ns'
  have late := Compact.runs second _ fit_marks mark_
  rw [show b=wide second (select first t) from rfl,shrink_wide] at late
  have run := Routine.seq_runs 0 early late
  refine ⟨select second u,run.mono ?_ (max_le le_rfl early.output_size),
    fields,bridges,links,active⟩
  have fixed : clearGuards.cost+1+(enterStitch.cost+1+(1+1+footStep.cost))+1+
      (enterMark.cost+1+1)≤45 := by decide
  have step : rowStep.cost+2+(markStep.cost+2)=36 := by decide
  have mult := congrArg (fun n => I.visible.length*n) step
  simp only [sewCost,stitchCost,markCost,Nat.mul_add] at mult ⊢
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
