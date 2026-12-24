module

public import DCH.Merger.Machine.ScanPivotDynamicCost
public import DCH.Merger.Machine.ScanPivotDynamicCampaign
import Mathlib.Tactic

/-! The complete two-book replacement lifted through priority coding and both permanent rims. The public merger contract has no geometric or side-order restriction beyond the caller's legal edit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Symbolic Filter
open Specialized (Setting)
variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Setting}
  {v : Concrete s} {id k t : ℕ} {ans : CallResult (Concrete s)} {loc : LocatorTable}
  {r : CallResult (State Online.scale)}
local notation "J" => I.replace d p L
local notation "report_" => Inputs.report I (I.replace d p L)
local notation "arena_" => (Ultrafilter.toFilter (Scale.filter Online.scale))
local notation "before_" => 1+I.left.length+I.right.length
local notation "during_" => 1+I.left.length+I.right.length+L.length
variable {w z : ResidentState} {out : CallResult ResidentState} {peak_ time added : ℕ}
local notation "newNames_" => Tie.Book.extend (State.serial w.base) (LocatorTable.locate loc)
  (Inputs.report I (I.replace d p L))
local notation "first_" => Tie.Book.first I

theorem spec : Merger.Spec ops represented potential rate where
  locators _ _ _ ready := Symbolic.Rep.locators ready
  live _ _ _ ready := live_bound ready
  create_total _ legal := create_total legal
  create_correct _ legal _ run := ⟨_,create_correct legal run⟩
  replace_total _ _ _ ready _ _ _ edit := replace_total ready edit
  replace_correct _ _ _ ready _ _ _ edit _ run := ⟨_,replace_correct ready edit run⟩

theorem complete (ready : represented w I loc) (edit : LegalReplace I d p L) :
    ∃out,ops.replace w d (loc.locate p) L out ∧
      ∃next,represented out.state (J) next ∧ out.output=(report_).map next.locate ∧
      out.output.map (ops.read out.state)=(report_).map some ∧
      (∀q∈I.visible,q∈(J).visible → next.locate q=loc.locate q) ∧
      out.time+potential out.state≤potential w+rate*(1+L.length+(report_).length) ∧
      out.peak≤rate*(during_) ∧ ops.space out.state≤rate*(1+(J).left.length+(J).right.length) := by
  obtain ⟨ans,run⟩ := replace_total ready edit
  obtain ⟨next,valid,order,stable,bill,high⟩ := spec.replace_correct _ _ _ ready _ _ _ edit _ run
  rw [order,List.length_map] at bill
  exact ⟨ans,run,next,valid,order,by
    rw [order,List.map_map]
    exact List.map_congr_left (fun _ m => (spec.locators _ _ _ valid).2 _ (List.mem_filter.mp m).1),
    stable,bill,high,live_bound valid⟩

theorem project_update (ready : represented w I loc) (edit : LegalReplace I d p L)
    (run : ops.replace w d (loc.locate p) L out) (b : s∈out.state.base.support) :
    ∃(a : s∈w.base.support) (r : CallResult (Concrete s)) (added k : ℕ),
      Tracked s (w.base.view s a) (w.books s a) d (loc.locate p) L r added
        (out.state.books s b) k ∧
      r.state=out.state.base.view s b ∧ r.output=out.output ∧
      r.time+added+k=out.time ∧ r.peak+added+25*w.base.volume+64*k=out.peak ∧
      Specialized.Returned s (w.base.view s a) I (J) loc.locate L r ∧
      k+out.state.saved≤w.saved+6*bound*(1+L.length) := by
  obtain ⟨t,peak,added,k,exec,clock,high⟩ := run
  obtain ⟨sub,a,trace⟩ := exec s b
  obtain ⟨old,rep⟩ := Symbolic.Rep.members ready s a
  have post := Specialized.replace_correct old (Symbolic.fits (d:=d) (p:=p) old sub)
    (Symbolic.Rep.legal ready) rep edit trace.run
  refine ⟨a,_,added,k,trace,rfl,rfl,clock.symm,high.symm,post,?_⟩
  rw [←out.state.same _ b,←w.same _ a]
  exact trace.paid

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction
