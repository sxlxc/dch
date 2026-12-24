module

public import DCH.Merger.Machine.ReplaceUniformOperations
import Mathlib.Tactic

/-! The merger contract and one complete call with both parts of the clock. The two sides use the same execution relation and rate. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open scoped Classical

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
  {w : State Online.scale} {loc : LocatorTable}
local notation "J" => I.replace d p L
local notation "report_" => Inputs.report I (I.replace d p L)

theorem live (M : Meter) (ready : Rep w I loc) :
    (ops M).space w≤rate M*(1+I.left.length+I.right.length) :=
  ready.live.trans (Nat.mul_le_mul_right _ (rate_le M))

theorem spec (M : Meter) : Merger.Spec (ops M) Rep (potential M) (rate M) where
  locators _ _ _ ready := ready.locators
  live _ _ _ ready := live M ready
  create_total _ legal := Symbolic.create_total Online.scale legal
  create_correct _ legal _ run := ⟨_,create_correct legal run⟩
  replace_total _ _ _ ready _ _ _ edit := replace_total M ready edit
  replace_correct _ _ _ ready _ _ _ edit _ run := ⟨_,replace_correct ready edit run⟩

theorem replace (M : Meter) (ready : Rep w I loc) (edit : LegalReplace I d p L) :
    ∃out,(ops M).replace w d (loc.locate p) L out ∧ ∃next,Rep out.state (J) next ∧
      out.output=(report_).map next.locate ∧
      out.output.map ((ops M).read out.state)=(report_).map some ∧
      (∀q∈I.visible,q∈(J).visible → next.locate q=loc.locate q) ∧
      out.time+potential M out.state≤potential M w+rate M*(1+L.length+(report_).length) ∧
      out.peak≤rate M*(1+I.left.length+I.right.length+L.length) ∧
      (ops M).space out.state≤rate M*(1+(J).left.length+(J).right.length) := by
  obtain ⟨ans,run⟩ := replace_total M ready edit
  obtain ⟨valid,order,held,cost,peak⟩ := replace_correct ready edit run
  rw [order,List.length_map] at cost
  refine ⟨ans,run,_,valid,order,?_,held,cost,peak,live M valid⟩
  rw [order,List.map_map]
  exact List.map_congr_left fun q m => valid.locators.2 q (List.mem_filter.mp m).1

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
