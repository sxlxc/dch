module

public import DCH.Merger.Machine.ReplaceDirectActive

import Mathlib.Tactic

/-! One side-independent Replace relation. The pointer for the existing locator is passed through unchanged. The time includes choosing the root and storing the returned active side. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

def combine {U : Inputs} {X : Finset Point} (w : Active I) (elapsed : ℕ)
    (result : CallResult (Model U d X)) : CallResult (Active U) :=
  ⟨⟨d,X,result.state⟩,result.output,elapsed+result.time+8,w.size+elapsed+result.peak+8⟩

inductive Replace (w : Active I) (d : Bool) (handle : ℕ) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) : {U : Inputs} → CallResult (Active U) → Prop where
  | run {U : Inputs} {X : Finset Point} {v : Model I d X} {elapsed : ℕ}
      {out : CallResult (Model U d X)} (select : Select w d v elapsed)
      (step : v.Step handle L reuse csp out) :
      Replace w d handle L reuse csp (combine w elapsed out)

def callRate (csp : ℕ) := stepRate csp+25
def callPeak (csp : ℕ) := stepSpace csp+153

structure Complete (w : Active I) (L : List Point) (csp : ℕ) {U : Inputs}
    (ans : CallResult (Active U)) : Prop where
  valid : ans.state.Valid
  read : ans.state.locators.Valid U
  report : ans.output=(I.report U).map ans.state.loc
  preserved : ∀q∈I.points,q∈U.points → ans.state.loc q=w.loc q
  events : ∀a∈I.eventSet,a∈U.eventSet → ans.state.source.addr a=w.source.addr a
  work : ans.time+ans.state.phi csp≤w.phi csp+callRate csp*(1+L.length+ans.output.length)
  scratch : ans.peak≤callPeak csp*(1+I.left.length+I.right.length+L.length)
  live : ans.state.size≤128*(1+U.left.length+U.right.length)


variable {X : Finset Point} {v : Model I d X}
  {w : Active I} {U : Inputs} {ans : CallResult (Active U)}
  {elapsed : ℕ} {result : CallResult (Model U d X)}
local notation "setup_" => Select w d v elapsed
local notation "step_" => Model.Step v (Active.loc w p) L reuse csp result
local notation "branch_" => Replace w d (Active.loc w p) L reuse csp ans

theorem Replace.correct (run : branch_) (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    U=(J) ∧ Complete w L csp ans := by
  cases run with
  | @run A a k answer select step =>
    obtain ⟨valid,heap,loc,credit,fee⟩ := select.correct ok
    rw [←loc] at step
    obtain ⟨eq,done⟩ := step.correct valid legal gp gp' ex ex'
    refine ⟨eq,done.valid,done.read,done.report,?_,?_,?_,?_,done.live⟩
    · rw [←loc];exact done.preserved
    · rw [←heap];exact done.events
    · have bound := done.work
      have due := credit csp
      change k+answer.time+8+answer.state.phi csp≤w.phi csp+callRate csp*(1+L.length+answer.output.length)
      rw [callRate,Nat.add_mul]
      omega
    · have bound := done.scratch
      have held : w.size≤128*(1+I.left.length+I.right.length) := Model.Valid.size ok
      change w.size+k+answer.peak+8≤callPeak csp*(1+I.left.length+I.right.length+L.length)
      rw [callPeak,Nat.add_mul]
      omega

theorem Active.Valid.total (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : Startup.Inside I d p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf w.source.A w.source.B).owns I q i) (large : 125≤csp) :
    ∃ans : CallResult (Active (J)),Replace w d (w.loc p) L reuse csp ans := by
  obtain ⟨A,a,k,select⟩ := ok.select d
  obtain ⟨valid,heap,loc,_,_⟩ := select.correct ok
  rw [←heap] at policy
  obtain ⟨out,step⟩ := valid.total legal gp gp' ex ex' (valid.in_range inside) policy large
  rw [loc] at step
  exact ⟨_,.run select step⟩

end Direct

end DCH.Merger.Physical.PaperReplace
