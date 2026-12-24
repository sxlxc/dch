module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.LocatedPayload
public import DCH.Merger.AlignedCandidate
public import DCH.Merger.EndpointExpenses
import Mathlib.Tactic

/-! Single-ended scans at the beginning or end of a reopened
interval. Evaluate the search once, retaining the cursor pair at a hit
and charging the last comparison even when there is no hit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {L M : List Point} {α β : Type}
local notation "A" => UpperChain S
local notation "D" => UpperChain U
local notation "Event" => PhaseEvent S T H
local notation "W" => sharpWindows S U

namespace Overlay

variable {l r : ℝ} (sta : EdgeTape (UpperChain S) α) (mov : EdgeTape (UpperChain U) β)
  (i : AlignedArray (UpperChain S) l r) (o : AlignedArray (UpperChain U) l r)

def boundaryScan (back : Bool) : TimeM ℕ (Option Point × Option (α × β)) := do
  let s := scanArrays back l r (i.cursor back) (o.cursor back)
  TimeM.tick (s.visits+7)
  pure (s.hit,sta.collect mov s)

def boundarySpec (S U : Finset Point) (back : Bool) (l r : ℝ) : ScanResult :=
  if back then scanBackward l r (sharpWindows S U l r).1.middle.reverse (sharpWindows S U l r).2.middle.reverse
  else scanInversion l r (sharpWindows S U l r).1.middle (sharpWindows S U l r).2.middle

theorem boundary_exact (back : Bool) :
    let model := boundarySpec S U back l r
    let reply := boundaryScan sta mov i o back
    reply.ret.1=model.hit ∧ reply.time=model.visits+7 ∧
      ∀z,model.hit=some z → sta.Identifies mov z reply.ret.2 := by
  have eq : (scanArrays back l r (i.cursor back) (o.cursor back)).asList = boundarySpec S U back l r := by
    cases back
    · rw [scanArrays_forward,i.cursor_items (upperChain_increasing S),o.cursor_items (upperChain_increasing U)];rfl
    · rw [scanArrays_backward,i.cursor_items (upperChain_increasing S),o.cursor_items (upperChain_increasing U)];rfl
  have hit := congrArg ScanResult.hit eq
  simp only [boundaryScan,TimeM.time_bind,TimeM.time_tick,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_pure,add_zero]
  refine ⟨hit,congrArg (·+7) (congrArg ScanResult.visits eq),?_⟩
  exact fun z found => sta.collect_hit mov (upperChain_increasing S) (upperChain_increasing U)
    (hit.trans found)

def alignmentWork (c : ColumnArray L) (l r : ℝ) := (c.keys.search l).2+(c.keys.search r).2+5

theorem alignment_cost (c : ColumnArray L) (l r : ℝ) :
    alignmentWork c l r ≤ 2*SplitArray.potential c.keys.size+21 := by
  have a := splitArrayBound c.keys l
  have b := splitArrayBound c.keys r
  change (c.keys.search l).2+_+_≤_ at a
  change (c.keys.search r).2+_+_≤_ at b
  unfold alignmentWork
  omega

end Overlay

end DCH.Merger
