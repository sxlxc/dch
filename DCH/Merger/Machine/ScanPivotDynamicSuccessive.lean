module

public import DCH.Merger.Machine.ScanPivotDynamicQuota
import Mathlib.Tactic

/-! Compose the post-state from each update with the pre-state of the next, switching sides freely. The potential is the sum of both layout accounts and the scaled merger potential. -/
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
variable {c : Extended.Request} {cs : List Extended.Request}

def Permitted (csp : ℕ) : {I : Inputs} → Active I → List Extended.Request → Prop
  | _,_,[] => True
  | I,w,c::cs => Available w c.side c.pivot c.fresh ∧
    ∀r : CallResult (Active (c.apply I)),
      Replace w c.side (w.loc c.pivot) c.fresh (fun _ => none) csp r → Permitted csp r.state cs

inductive Runs (csp : ℕ) :
    {I : Inputs} → Active I → List Descriptor → List Descriptor → ℕ → ℕ → List Extended.Request →
    {Y : Inputs} → Active Y → List Descriptor → List Descriptor → ℕ → ℕ → ℕ → Prop
  | done {I : Inputs} {w : Active I} {f g i j} (now : ReadyBooks w f g i j) :
      Runs csp w f g i j [] w f g i j 0
  | step {I Y : Inputs} {w : Active I} {c : Extended.Request} {out : CallResult (Active (c.apply I))}
      {cs f g i j a b m n work left right u v k} {z : Active Y}
      (now : ReadyBooks w f g i j)
      (run : Renewed w c.side c.pivot c.fresh (fun _ => none) csp f g i j out left right u v k)
      (peak : room out f g k≤capacity csp*(1+I.left.length+I.right.length+c.fresh.length))
      (rest : Runs csp out.state left right u v cs z a b m n work) :
      Runs csp w f g i j (c::cs) z a b m n (k+work)

theorem successive (ready : ReadyBooks w f g i j) (gp : GeneralPosition I.points) (ex : exclusive I)
    (legal : Safe I cs) (open_ : Permitted csp w cs) (large : 125≤csp) :
    ∃(z : Active (Extended.finish I cs)) (a b : List Descriptor) (m n work : ℕ),
      Runs csp w f g i j cs z a b m n work ∧ ReadyBooks z a b m n ∧
      work+(m+n+scale*z.phi csp)≤ i+j+scale*w.phi csp+rate csp*budget I cs := by
  induction cs generalizing I f g i j with
  | nil => exact ⟨_,_,_,_,_,_,.done ready,ready,by simp [budget,Extended.finish]⟩
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := legal
    obtain ⟨available,later⟩ := open_
    obtain ⟨out,_,_,_,_,k,step⟩ := renew (reuse:=fun _ => none) ready first.1 gp first.2.1
      ex first.2.2 available (by simp) large
    obtain ⟨z,a,b,m,n,t,steps,final_,total⟩ :=
      ih step.installed first.2.1 first.2.2 rest (later out step.call)
    refine ⟨_,_,_,_,_,_,.step ready step (step.room_bound ready) steps,final_,?_⟩
    have price := step.price
    rw [step.post.report,List.length_map] at price
    change k+t+(m+n+scale*z.phi csp)≤_
    rw [budget,Nat.mul_add,Extended.Request.size,Extended.Request.apply]
    omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
