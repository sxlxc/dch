module

public import DCH.Merger.Machine.ScanPivotJoinPosting
public import DCH.Merger.Machine.ScanPivotJoinRebase
public import DCH.Merger.Machine.ReplaceDirectExecuteSide
import Mathlib.Tactic

/-! Charge the one-time activation budgets in the actual selected branch of every call, including side switches following a source splice. The direct clock already contains the cost of selecting roots, the splice, and result assembly. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Exchange TreeSplitter

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Active I} {v : Model I d X}
  {p : Point} {L : List Point} {handle csp t k : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Active U)}
local notation "J" => I.replace d p L

def charge (w : Active I) (d : Bool) := if d=w.side then 0 else 2048*w.model.deque

inductive Posted (w : Active I) : (d : Bool) → {X : Finset Point} → Model I d X → ℕ → Prop
  | same : Posted w w.side w.model 0
  | swap {z : Model I (!w.side) (I.side w.side).toFinset}
      (turn : Model.Turn I w.side w.model z 16)
      (shared : ∀d,layout z d=layout w.model d)
      (retired : z.table=w.model.other)
      (receipt : ∃(out : List (Exchange.Record w.model.other w.fixed w.model.K)),
        Posting w.source.heap w.loc (layout w.model w.side) w.model.other
          (outside w.model.arc.rev) out (64*w.model.deque) ∧
          HEq (inside z.arc.main) out ∧ HEq (outside z.arc.rev) (inside w.model.arc.main)) :
      Posted w (!w.side) z (2048*w.model.deque)

private theorem matching {z : Model I (!d) (I.side d).toFinset}
    (run : Model.Turn I d v z t) (ok : v.Valid) :
    ∃(out : List (Exchange.Record v.other X v.K)),
        Posting v.source.heap v.loc (layout v d) v.other
          (outside v.arc.rev) out (64*v.deque) ∧
          HEq (inside z.arc.main) out ∧ HEq (outside z.arc.rev) (inside v.arc.main) := by
  cases run with
  | roots v a same =>
    obtain ⟨post_,rev⟩ := exchanged same.toSwapped (stored ok).2
    exact ⟨_,post_,HEq.rfl,heq_of_eq rev⟩

theorem posting (sel : Select w d v t) (ok : w.Valid) (csp : ℕ) :
    Posted w d v (charge w d) ∧
      6000*v.phi csp+charge w d≤6000*w.phi csp := by
  cases sel with
  | same => exact ⟨by rw [charge,ite_eq_left rfl];exact .same,by simp [charge,Active.phi]⟩
  | @swap z n run =>
    have e : (!w.side)≠w.side := by cases w.side <;> decide
    rw [charge,ite_eq_right e]
    obtain ⟨_,eq,layout_,_,fee⟩ := flip run ok csp
    have tm := (run.correct ok).2.2.2.2.2.2
    subst n
    refine ⟨.swap run layout_ eq ?_,by unfold Active.phi;omega⟩
    exact matching run ok

structure Invoice (w : Active I) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (ans : CallResult (Active U)) : Prop where
  current : Stored w.model
  after : Stored ans.state.model
  trace : ∃(X : Finset Point) (m : Model I d X) (t : ℕ)
      (result : CallResult (Model U d X)),
    Select w d m t ∧ Stored m ∧ Posted w d m (charge w d) ∧
    m.Step (m.loc p) L reuse csp result ∧
    (p∉L → (∃lo hi,CandidateRead.Delivered m (m.loc p) lo p hi L reuse result) ∧ Preserved m p result.state) ∧
    ans=combine w t result
  bound : 6000*ans.time+charge w d+6000*ans.state.phi csp ≤
    6000*w.phi csp+6000*callRate csp*(1+L.length+ans.output.length)


private theorem finish_bill {time old new charge_ k n m u v : ℕ}
    (run : k+new≤old+v*(1+n+m)) (swapped : 6000*old+charge_≤6000*u) (clock : time≤17) :
    6000*(time+k+8)+charge_+6000*new≤6000*u+6000*(v+25)*(1+n+m) := by
  rw [Nat.mul_assoc 6000 (v+25),Nat.add_mul v]
  omega

theorem invoice (run : Replace w d (w.loc p) L reuse csp ans)
    (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    Invoice w d p L reuse csp ans := by
  cases run with
  | @run A a k result sel step =>
    obtain ⟨valid,_,same,_,short⟩ := sel.correct ok
    obtain ⟨sent,bound⟩ := posting sel ok csp
    rw [←same] at step
    obtain ⟨eq,post_⟩ := step.correct valid legal gp gp' ex ex'
    subst U
    exact ⟨stored ok,stored post_.valid,
      ⟨_,a,k,result,sel,stored valid,sent,step,fun gone => by
        obtain ⟨lo,hi,delivered⟩ := step.candidates valid legal gone
        exact ⟨⟨lo,hi,delivered⟩,preserved delivered valid post_.valid⟩,rfl⟩,
      finish_bill post_.work bound short⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
