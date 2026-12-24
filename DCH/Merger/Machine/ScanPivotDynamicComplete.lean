module

public import DCH.Merger.Machine.ScanPivotDynamicUnrestricted
import Mathlib.Tactic

/-! Execute a legal direct call in either orientation, from arbitrary resident splitter history. The post-state includes exact ordered reports and surviving public locators, both resident descriptor books and their remaining accounts. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp : ℕ}
  {X : Finset Point} {w : Active I} {v : Model I d X}
  {ans : CallResult (Active Y)} {f g : List Descriptor} {i j t : ℕ}
local notation "J" => I.replace d p L

variable {a b : List Descriptor} {m n work : ℕ}

structure MeasuredCall (w : Active I) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (f g : List Descriptor) (i j : ℕ) (ans : CallResult (Active Y))
    (a b : List Descriptor) (m n work : ℕ) : Prop where
  call : Replace w d (w.loc p) L reuse csp ans
  trace : ∃(X : Finset Point) (v : Model I d X) (elapsed : ℕ) (out : CallResult (Model Y d X)) (k : ℕ),
    Select w d v elapsed ∧
    Fore v (choose w d f g) (choose w d i j) ∧ Deep v (choose w d g f) (choose w d j i) ∧
    Transition I d p L reuse csp (choose w d f g) (choose w d g f)
      (choose w d i j) (choose w d j i) v out a b m n k ∧
    ans=combine w elapsed out ∧ work=ans.time+k
  post : Complete w L csp ans
  installed : Resident ans.state a b m n
  price : work+(m+n+scale*ans.state.phi csp) ≤
    i+j+scale*w.phi csp+rate csp*(1+L.length+ans.output.length)

private theorem total_cost {x y i j m n k h t z v q : ℕ}
    (direct : t+h≤v+q*(1+x+y)) (later : k+m+n≤ i+j+20076*z) (small : z≤t) :
    t+k+(m+n+scale*h)≤ i+j+scale*v+(scale*q+160)*(1+x+y) := by
  unfold scale
  rw [Nat.add_mul,Nat.mul_assoc 26069]
  omega

theorem measure (run : Replace w d (w.loc p) L reuse csp ans)
    (ready : Resident w f g i j) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    ∃a b m n work,MeasuredCall w d p L reuse csp f g i j ans a b m n work := by
  have post := (run.correct ready.ready.valid legal gp gp' ex ex').2
  cases run with
  | @run X v elapsed out sel step =>
    have moved := Replace.run sel step
    obtain ⟨pre,_,loc,_,_⟩ := sel.correct ready.ready.valid
    obtain ⟨l,r⟩ := resident_select sel ready
    rw [←loc] at step
    obtain ⟨_,_,_,_,k,trace,left,right,fee⟩ :=
      transition step pre legal post.valid l r
    refine ⟨_,_,_,_,_,moved,⟨_,_,_,_,_,sel,l,r,trace,rfl,rfl⟩,post,
      ⟨⟨post.valid,left,right.stored⟩,right⟩,?_⟩
    rw [show choose w d i j+choose w d j i=i+j by unfold choose;split <;> omega] at fee
    exact total_cost post.work fee (by dsimp only [combine];omega)

theorem complete_call (ready : Resident w f g i j) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : Startup.Inside I d p L)
    (policy : ∀q∈L,∀a,reuse q=some a → (basesOf w.source.A w.source.B).owns I q a)
    (large : 125≤csp) :
    ∃ans : CallResult (Active (J)),∃a b m n work,MeasuredCall w d p L reuse csp f g i j ans a b m n work := by
  obtain ⟨_,run⟩ := ready.ready.valid.total legal gp gp' ex ex' inside policy large
  exact ⟨_,measure run ready legal gp gp' ex ex'⟩

theorem MeasuredCall.room_bound {ans : CallResult (Active (I.replace d p L))}
    (run : MeasuredCall w d p L reuse csp f g i j ans a b m n work)
    (old : ReadyBooks w f g i j) : room ans f g work≤capacity csp*(1+I.left.length+I.right.length+L.length) := by
  let limit := 1+I.left.length+I.right.length+L.length
  have fund : w.phi csp≤endowment csp*(I.left.length+I.right.length) := old.valid.funds csp
  have prior : w.size≤128*(1+I.left.length+I.right.length) := old.valid.size
  have total := result_count I d p L
  have reported : ans.output.length≤(J).visible.length := by
    rw [run.post.report,List.length_map]
    exact List.length_filter_le ..
  have small := reported.trans (visible_length _)
  have used := Nat.mul_le_mul_left (rate csp) (show 1+L.length+ans.output.length≤2*limit by unfold limit;omega)
  rw [Nat.mul_left_comm] at used
  have cash := Nat.mul_le_mul_left (endowment csp)
    (show I.left.length+I.right.length≤limit by unfold limit;omega)
  have scratch := run.post.scratch
  obtain ⟨_,amount,both⟩ := old.space
  have charged := run.price
  change _≤capacity csp*limit
  rw [capacity,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 64,Nat.add_mul,
    Nat.add_mul,Nat.mul_assoc scale,Nat.mul_assoc 2]
  unfold scale room limit at *
  omega


end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
