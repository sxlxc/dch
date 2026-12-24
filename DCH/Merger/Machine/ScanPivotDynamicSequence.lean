module

public import DCH.Merger.Machine.ScanPivotDynamicLinked
import Mathlib.Tactic

/-! An arbitrary number of measured blank-slab or retaining requests can switch sides. The successive descriptor books are the same physical objects. The account telescopes through all chosen source and heap changes. -/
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

open PaperReplace.Extended (Safe budget)

def Reusable (w : Active I) (c : Extended.Request) :=
  ∃(X : Finset Point) (v : Model I c.side X) (t : ℕ),Select w c.side v t ∧ Clear v c.pivot c.fresh

def DirectCall (w : Active I) (c : Extended.Request) (csp : ℕ) (out : CallResult (Active (c.apply I))) :=
  Short w c.side c.pivot c.fresh (fun _ => none) csp out

def Unchanged (csp : ℕ) : {I : Inputs} → Active I → List Extended.Request → Prop
  | _,_,[] => True
  | I,w,c::cs => Reusable w c ∧ ∀out : CallResult (Active (c.apply I)),
      DirectCall w c csp out → Unchanged csp out.state cs

structure ReadyBooks (w : Active I) (f g : List Descriptor) (i j : ℕ) : Prop where
  valid : w.Valid
  front : Fore w.model f i
  rear : Rear w.model g j

theorem ReadyBooks.space (s : ReadyBooks w f g i j) :
    (f.map Ordinary.cells).sum+(g.map Ordinary.cells).sum≤24*w.size ∧ i+j≤60000*w.size ∧
      w.size+(f.map Ordinary.cells).sum+(g.map Ordinary.cells).sum≤8000*(1+I.left.length+I.right.length) :=
  occupied s.valid s.front s.rear

inductive Chain (csp : ℕ) :
    {I : Inputs} → Active I → List Descriptor → List Descriptor → ℕ → ℕ → List Extended.Request →
    {Y : Inputs} → Active Y → List Descriptor → List Descriptor → ℕ → ℕ → ℕ → Prop
  | done {I : Inputs} {w : Active I} {f g i j} (now : ReadyBooks w f g i j) :
      Chain csp w f g i j [] w f g i j 0
  | step {I Y : Inputs} {w : Active I} {c : Extended.Request} {out : CallResult (Active (c.apply I))}
      {cs f g i j a b m n work} {z : Active Y}
      (now : ReadyBooks w f g i j)
      (closed : DirectCall w c csp out)
      (actual : Replace w c.side (w.loc c.pivot) c.fresh (fun _ => none) csp out)
      (post : Complete w c.fresh csp out)
      (rest : Chain csp out.state (choose w c.side f g) (choose w c.side g f)
        (choose w c.side i j) (choose w c.side j i) cs z a b m n work) :
      Chain csp w f g i j (c::cs) z a b m n (out.time+work)

variable {c : Extended.Request} {cs : List Extended.Request}

theorem total_skip (ok : w.Valid) (gp : GeneralPosition I.points) (ex : exclusive I)
    (legal : c.Legal I) (can_ : Reusable w c) (csp : ℕ) :
    ∃out : CallResult (Active (c.apply I)),DirectCall w c csp out := by
  obtain ⟨_,v,t,sel,clear⟩ := can_
  obtain ⟨out,step⟩ := skip (reuse:=fun _ => none) (sel.correct ok).1 legal.1 gp legal.2.1
    ex legal.2.2 clear (by simp) csp
  exact ⟨_,_,v,t,out,sel,step,rfl⟩

theorem sequence (ready : ReadyBooks w f g i j) (gp : GeneralPosition I.points) (ex : exclusive I)
    (legal : Safe I cs) (open_ : Unchanged csp w cs) :
    ∃(z : Active (Extended.finish I cs)) (a b : List Descriptor) (m n work : ℕ),
      Chain csp w f g i j cs z a b m n work ∧ ReadyBooks z a b m n ∧
      i+j=m+n ∧ work+z.phi csp≤w.phi csp+callRate csp*budget I cs := by
  induction cs generalizing I f g i j with
  | nil => exact ⟨_,_,_,_,_,_,.done ready,ready,rfl,by simp [budget,Extended.finish]⟩
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := legal
    obtain ⟨available,later⟩ := open_
    obtain ⟨out,closed⟩ := total_skip ready.valid gp ex first available csp
    obtain ⟨run,post,left,right⟩ := Short.valid closed ready.valid first.1 gp first.2.1
      ex first.2.2 ready.front ready.rear
    obtain ⟨z,a,b,m,n,t,steps,final_,balance,total⟩ :=
      ih ⟨post.valid,left,right⟩ first.2.1 first.2.2 rest (later out closed)
    refine ⟨_,_,_,_,_,_,.step ready closed run post steps,final_,?_,?_⟩
    · unfold choose at balance
      split at balance <;> omega
    · have price := post.work
      rw [post.report,List.length_map] at price
      change out.time+t+z.phi csp≤_
      rw [budget,Nat.mul_add,Extended.Request.size]
      omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
