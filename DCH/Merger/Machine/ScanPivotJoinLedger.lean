module

public import DCH.Merger.Machine.ScanPivotJoinBatch
import Mathlib.Tactic

/-! Every switched direct invocation in a mixed public history pays for all newly opened joined roots and all untouched opening credits together. The logarithmic searches inside ordinary child handles retain their original splitter clock. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Exchange

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Active I} {v : Model I d X}
  {p : Point} {L : List Point} {csp n : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Active U)}

theorem Posted.service {fee : ℕ} (posted : Posted w d v fee) (turn : d≠w.side)
    (batch : Batch _ _ _ (outside w.model.arc.rev) n) :
    ∃(qs : List (Exchange.Record w.model.other w.fixed w.model.K)) (k u : ℕ),
      HEq (inside v.arc.main) qs ∧ HEq (outside v.arc.rev) (inside w.model.arc.main) ∧
      Posting w.source.heap w.loc (layout w.model w.side) w.model.other
        (outside w.model.arc.rev) qs (64*w.model.deque) ∧
      Filled w.source.heap w.loc (layout w.model w.side) batch k u ∧
      32*k+32*u≤fee+6000*n := by
  cases posted with
  | same => exact absurd rfl turn
  | swap _ _ _ receipt =>
    obtain ⟨qs,post_,same,back⟩ := receipt
    obtain ⟨_,_,visited,cost⟩ := fill post_ batch
    exact ⟨qs,_,_,same,back,post_,visited,by omega⟩

theorem Invoice.switched (inv : Invoice w d p L reuse csp ans) (turn : d≠w.side)
    (batch : Batch _ _ _ (outside w.model.arc.rev) n) (clock : n≤ans.time) :
    ∃k u,Filled w.source.heap w.loc (layout w.model w.side) batch k u ∧
      32*k+32*u≤6000*ans.time+charge w d ∧
      32*k+32*u+6000*ans.state.phi csp≤
        6000*w.phi csp+6000*callRate csp*(1+L.length+ans.output.length) := by
  obtain ⟨_,_,_,_,_,_,posted,_⟩ := inv.trace
  obtain ⟨_,k,u,_,_,_,work,cost⟩ := posted.service turn batch
  have := inv.bound
  exact ⟨k,u,work,by omega,by omega⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
