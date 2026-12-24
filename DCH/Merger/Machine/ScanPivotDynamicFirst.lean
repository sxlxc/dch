module

public import DCH.Merger.Machine.ScanPivotDynamicAudited
import Mathlib.Tactic

/-! A complete creation followed by any legal interior direct replacement, including an immediate reversal of sides. The work includes the joined input root and its two exact arms, as well as the forward activated queries. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary Seeding
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp : ℕ}
  {X : Finset Point} {w : Active I} {v : Model I d X}
  {ans : CallResult (Active Y)} {f g : List Descriptor} {i j t : ℕ}
local notation "J" => I.replace d p L

structure Measured (w : Active I) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ)
    (f g : List Descriptor) (i j : ℕ) (ans : CallResult (Active Y)) (work after : ℕ) : Prop where
  call : Replace w d (w.loc p) L reuse csp ans
  post : Complete w L csp ans
  executed : Audit w d p L reuse csp f g i j ans work after
  fee : work+after+scale*ans.state.phi csp≤
    i+j+scale*w.phi csp+rate csp*(1+L.length+ans.output.length)

theorem replace (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (front : Fore w.model f i) (back : Rear w.model g j)
    (inside : Startup.Inside I d p L)
    (policy : ∀q∈L,∀a,reuse q=some a → (basesOf w.source.A w.source.B).owns I q a)
    (large : 125≤csp) :
    ∃ans : CallResult (Active (J)),∃work after,
      Measured w d p L reuse csp f g i j ans work after := by
  obtain ⟨r,run⟩ := ok.total legal gp gp' ex ex' inside policy large
  obtain ⟨k,u,trace,cost⟩ :=
    audit ok legal gp gp' ex ex' front back (invoice run ok legal gp gp' ex ex')
  exact ⟨_,_,_,run,(run.correct ok legal gp gp' ex ex').2,trace,cost⟩

def initialRate (csp : ℕ) := assembleRate+8080416+scale*endowment csp

private theorem creation_cost {side : Bool} {b : Builder I side} {n : ℕ}
    (made : Ordinary.Created b f g n i j) (csp : ℕ) :
    n+i+j+scale*b.result.state.phi csp ≤ initialRate csp*(1+I.left.length+I.right.length) := by
  have h : b.result.state.phi csp≤endowment csp*(1+I.left.length+I.right.length) :=
    (made.checked.valid.funds csp).trans (Nat.mul_le_mul_left _ (by omega))
  rw [initialRate,Nat.add_mul (assembleRate+8080416),Nat.mul_assoc scale]
  exact Nat.add_le_add made.costed (Nat.mul_le_mul_left _ h)

variable (side : Bool) in
theorem first_call (legal : I.Legal) (edit : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (crossed : Crossed (I.side (!side)).toFinset (I.side side).toFinset)
    (inside : Startup.Inside I d p L) (large : 125≤csp) :
    ∃(b : Builder I side) (f g : List Descriptor) (n i j : ℕ)
      (ans : CallResult (Active (J))) (work after : ℕ),
      Create I side b.result ∧ Direct.Created I b.result ∧ Ordinary.Created b f g n i j ∧
      Measured b.result.state d p L (fun _ => none) csp f g i j ans work after ∧
      n+work+after+scale*ans.state.phi csp ≤ initialRate csp*(1+I.left.length+I.right.length)+
        rate csp*(1+L.length+ans.output.length) := by
  obtain ⟨b,f,g,n,i,j,made⟩ := Ordinary.create side legal gp ex crossed
  have built : Create I side b.result := .run b made.run made.checked
  obtain ⟨front,back⟩ := made.anchored
  obtain ⟨ans,k,u,run⟩ := replace (reuse:=fun _ => none) built.correct.valid edit gp gp' ex ex'
    front back inside (by simp) large
  have := creation_cost made csp
  have := run.fee
  exact ⟨_,_,_,_,_,_,_,_,_,built,built.correct,made,run,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
