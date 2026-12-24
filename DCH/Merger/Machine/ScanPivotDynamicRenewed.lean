module

public import DCH.Merger.Machine.ScanPivotDynamicUpdated
import Mathlib.Tactic

/-! One measured replacement from a represented pair of books, including a possible root exchange. The updated merger and both installed books can serve as input to the next call. -/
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

def Available (w : Active I) (d : Bool) (p : Point) (L : List Point) :=
  ∃(X : Finset Point) (v : Model I d X) (n : ℕ),Select w d v n ∧ Guarded v p L

structure Renewed (w : Active I) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (f g : List Descriptor) (i j : ℕ) (ans : CallResult (Active Y))
    (a b : List Descriptor) (m n work : ℕ) : Prop where
  call : Replace w d (w.loc p) L reuse csp ans
  trace : ∃(X : Finset Point) (v : Model I d X) (elapsed : ℕ) (out : CallResult (Model Y d X)) (k : ℕ),
    Select w d v elapsed ∧
    Fore v (choose w d f g) (choose w d i j) ∧ Rear v (choose w d g f) (choose w d j i) ∧
    UpdatedBooks I d p L reuse csp (choose w d f g) (choose w d g f)
      (choose w d i j) (choose w d j i) v out a b m n k ∧
    ans=combine w elapsed out ∧ work=ans.time+k
  post : Complete w L csp ans
  installed : ReadyBooks ans.state a b m n
  price : work+(m+n+scale*ans.state.phi csp) ≤
    i+j+scale*w.phi csp+rate csp*(1+L.length+ans.output.length)

private theorem renewal_cost {x y i j m n k h t z v q : ℕ}
    (direct : t+h≤v+q*(1+x+y)) (later : k+m+n≤ i+j+10*x+23+20068*z) (small : z≤t) :
    t+k+(m+n+scale*h)≤ i+j+scale*v+(scale*q+160)*(1+x+y) := by
  unfold scale
  rw [Nat.add_mul,Nat.mul_assoc 26069]
  omega

theorem renew (ready : ReadyBooks w f g i j) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (available : Available w d p L)
    (policy : ∀q∈L,∀a,reuse q=some a → (basesOf w.source.A w.source.B).owns I q a)
    (large : 125≤csp) :
    ∃ans : CallResult (Active (J)),∃a b m n work, Renewed w d p L reuse csp f g i j ans a b m n work := by
  obtain ⟨_,v,t,sel,range⟩ := available
  obtain ⟨pre,source_,loc,_,_⟩ := sel.correct ready.valid
  obtain ⟨l,r⟩ := books sel ready.front ready.rear
  rw [←source_] at policy
  obtain ⟨out,a,b,m,n,k,trace,left,right,fee⟩ := updated pre legal gp gp' ex ex' l r range policy large
  have actual := trace.step
  rw [loc] at actual
  have run := Replace.run sel actual
  have post := (run.correct ready.valid legal gp gp' ex ex').2
  refine ⟨_,_,_,_,_,_,run,⟨_,_,_,_,_,sel,l,r,trace,rfl,rfl⟩,post,⟨post.valid,left,right⟩,?_⟩
  rw [show choose w d i j+choose w d j i=i+j by unfold choose;split <;> omega] at fee
  exact renewal_cost post.work fee (by dsimp only [combine];omega)

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
