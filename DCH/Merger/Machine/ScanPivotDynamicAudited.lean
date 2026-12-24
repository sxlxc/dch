module

public import DCH.Merger.Machine.ScanPivotDynamicDriven
import Mathlib.Tactic

/-! The chosen Step under each Select supplies both streams. Count the forward activated batch and the edited gap in the same amortized inequality, preserving all unconsumed credit. -/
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

def choose (w : Active I) (d : Bool) {α : Type} (left right : α) :=
  if d=w.side then left else right

theorem books (sel : Select w d v t) (front : Fore w.model f i) (back : Rear w.model g j) :
    Fore v (choose w d f g) (choose w d i j) ∧ Rear v (choose w d g f) (choose w d j i) := by
  cases sel with
  | same => simp only [choose,↓reduceIte];exact ⟨front,back⟩
  | swap turn =>
    have diff : (!w.side)≠w.side := by cases w.side <;> decide
    simp only [choose,ite_eq_right diff]
    have rotation := Ordinary.exchange (book:=f) (more:=g) (k:=i) (n:=j) turn
    exact ⟨rotation.2.mp back,rotation.1.mp front⟩

def scale := 26069
def rate (csp : ℕ) := scale*callRate csp+160

def Audit (w : Active I) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ)
    (f g : List Descriptor) (i j : ℕ) (ans : CallResult (Active Y)) (work after : ℕ) :=
  ∃(X : Finset Point) (v : Model I d X) (t : ℕ) (out : CallResult (Model Y d X))
      (n k u m h : ℕ),
    Select w d v t ∧ Stored v ∧ Posted w d v (Junction.charge w d) ∧
    Fore v (choose w d f g) (choose w d i j) ∧ Rear v (choose w d g f) (choose w d j i) ∧
    v.Step (v.loc p) L reuse csp out ∧
    Schedule.Marked v.arc.main.slots (marks w d) n ∧ Junction.charge w d=32*n ∧
    Schedule.Driven I d (v.loc p) L reuse csp n (marks w d) v out k u ∧
    Actions I d p L reuse csp (choose w d g f) (choose w d j i) v out m h ∧
    ans=combine w t out ∧ work=ans.time+32*k+m ∧ after=choose w d i j+32*u+h

private theorem prices {cost charge_ before after k u m h j s x y z : ℕ}
    (hold : 6000*cost+charge_+6000*after≤6000*before+6000*z*(1+x+y))
    (front : k+u≤s+80*cost) (sum : charge_=32*s)
    (reverse : m+h≤j+160*x+106+20068*cost) :
    cost+32*k+m+(32*u+h)+scale*after≤j+scale*before+(scale*z+160)*(1+x+y) := by
  unfold scale
  rw [Nat.add_mul,Nat.mul_assoc 26069]
  rw [Nat.mul_assoc 6000 z] at hold
  omega

theorem audit (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (front : Fore w.model f i) (back : Rear w.model g j)
    (inv : Invoice w d p L reuse csp ans) :
    ∃work after,Audit w d p L reuse csp f g i j ans work after ∧
      work+after+scale*ans.state.phi csp≤
        i+j+scale*w.phi csp+rate csp*(1+L.length+ans.output.length) := by
  obtain ⟨X,v,t,out,sel,stored_,posted,step,_,eq⟩ := inv.trace
  obtain ⟨pre,_,_,_,_⟩ := sel.correct ok
  obtain ⟨_,post⟩ := step.correct pre legal gp gp' ex ex'
  obtain ⟨f_,g_⟩ := books sel front back
  obtain ⟨n,marked,sum⟩ := posted.marked inv.current
  obtain ⟨k,u,forward,bound⟩ := Schedule.extract step stored_ marked
  obtain ⟨m,h,reverse,price⟩ := drive step pre legal post.valid g_
  refine ⟨_,_,⟨X,v,t,out,n,k,u,m,h,sel,stored_,posted,f_,g_,step,marked,sum,
    forward,reverse,eq,rfl,rfl⟩,?_⟩
  have le : out.time≤ans.time := by rw [eq];dsimp [combine];omega
  have both := prices (k:=k) (u:=u) (m:=m) (h:=h) (j:=choose w d j i)
    inv.bound (by omega) sum (by omega)
  have retained : choose w d i j+choose w d j i=i+j := by
    unfold choose
    split <;> omega
  unfold rate
  omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
