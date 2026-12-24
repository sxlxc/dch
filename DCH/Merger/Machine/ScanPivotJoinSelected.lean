module

public import DCH.Merger.Machine.ScanPivotJoinDriven
import Mathlib.Tactic

/-! The archive exchange supplies precisely the list of markers consumed by the direct call. Neither a list of queries nor a bound on its rounds is a hypothesis. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Schedule
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Active I} {v : Model I d X}
  {p : Point} {L : List Point} {csp n m : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Active U)}

private theorem turn {z : Model I (!d) (I.side d).toFinset}
    (rotation : Model.Turn I d v z n) (src : Stored v) :
    Marked z.arc.main.slots ((Exchange.outside v.arc.rev).map Schedule.initial) (64*v.deque) := by
  cases rotation with
  | roots v a swap =>
    have post_ := (exchanged swap.toSwapped src.2).1
    change Marked a.main.slots _ _
    rw [←inside_slots]
    exact marked post_

def marks (w : Active I) (d : Bool) :=
  if d=w.side then w.model.arc.main.slots.map (fun _ => (none : Schedule.Mark))
  else (Exchange.outside w.model.arc.rev).map Schedule.initial

theorem Posted.marked (issued : Posted w d v m) (src : Stored w.model) :
    ∃n,Marked v.arc.main.slots (marks w d) n ∧ m=32*n := by
  cases issued with
  | same => exact ⟨0,by rw [marks,ite_eq_left rfl];exact unchanged _,rfl⟩
  | swap swap =>
    have diff : (!w.side)≠w.side := by cases w.side <;> decide
    rw [marks,ite_eq_right diff]
    exact ⟨_,turn swap src,by omega⟩

def BatchRun (w : Active I) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (ans : CallResult (Active U)) (k u : ℕ) :=
  ∃(X : Finset Point) (v : Model I d X) (t : ℕ) (r : CallResult (Model U d X)) (n : ℕ),
    Select w d v t ∧ Stored v ∧ Posted w d v (charge w d) ∧
    Marked v.arc.main.slots (marks w d) n ∧ charge w d=32*n ∧
    Driven I d (v.loc p) L reuse csp n (marks w d) v r k u ∧
    (p∉L → (∃lo hi,CandidateRead.Delivered v (v.loc p) lo p hi L reuse r) ∧ Preserved v p r.state) ∧
    ans=combine w t r

theorem Invoice.extracted (inv : Invoice w d p L reuse csp ans) :
    ∃k u,BatchRun w d p L reuse csp ans k u ∧
      32*k+32*u≤6000*ans.time+charge w d ∧
      32*k+32*u+6000*ans.state.phi csp≤
        6000*w.phi csp+6000*callRate csp*(1+L.length+ans.output.length) := by
  obtain ⟨X,v,t,r,sel,mem,posted,step,frame,eq⟩ := inv.trace
  obtain ⟨n,slots,fee⟩ := posted.marked inv.current
  obtain ⟨k,u,trace,paid⟩ := extract step mem slots
  refine ⟨k,u,⟨X,v,t,r,n,sel,mem,posted,slots,fee,trace,frame,eq⟩,?_⟩
  have le : r.time≤ans.time := by rw [eq];dsimp [combine];omega
  have := inv.bound
  constructor <;> omega

end DCH.Merger.Physical.PaperReplace.Direct.Junction
