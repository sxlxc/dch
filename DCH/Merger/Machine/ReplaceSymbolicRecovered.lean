module

public import DCH.Merger.Machine.ReplaceSymbolicExtract

import Mathlib.Tactic

/-! Both nontrivial branches of Replace retain the actual bridge subcalls. Recover their arguments and returned public links on the caller's own source image, including the orientation change. -/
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


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}
namespace Online.Search
open Tie (Payload)
variable {s : Setting} {D : Finset Payload} {j : Journal}
  {X : Finset Point} {w : Model I d X} {a : Active I} {img : SourceImage Y}
  {reuse : Point → Option ℕ} {csp : ℕ}

structure Recorded (I : Inputs) (p : Point) (img : SourceImage Y) (j : Journal) : Prop where
  history : j.Logged I Y p j.C.loc j.C.xs img.heap
  names : ∀q∈Y.points,locate img.es q=j.C.loc q
  cells : ∀g,SharedHandle.Creation.cells g img.A img.B=j.C.xs g

theorem logged_branch {out : CallResult (Model (I.replace d p L) d X)}
    (run : Branch w p L (w.loc p) lo hi reuse csp out)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) :
    ∃j,Recorded I p out.state.source j ∧ Eligible j I (J) p d := by
  rcases run with hit|quiet_
  · cases hit with
    | run t _ phase _ =>
      obtain ⟨_,_,_,back⟩ := phase.result.posted
      obtain ⟨j,logged,bill⟩ := extract back.log legal gone
      refine ⟨j,⟨?_,?_,?_⟩,bill⟩
      · rw [logged.pointers,logged.sources];exact logged
      · rw [logged.pointers];exact back.located
      · rw [logged.sources];intro g;cases g <;> rfl
  · cases quiet_ with
    | run q _ _ frame =>
      obtain ⟨j,logged,bill⟩ := extract frame.frame.log legal gone
      refine ⟨j,⟨?_,?_,?_⟩,bill⟩
      · rw [logged.pointers,logged.sources];exact logged
      · rw [logged.pointers];exact frame.frame.names
      · rw [logged.sources];exact frame.cells

theorem logged_step {ans : CallResult (Model Y d X)}
    (step : w.Step (w.loc p) L reuse csp ans) (ok : w.Valid) (legal : LegalReplace I d p L)
    (ex : exclusive I) (gone : p∉L) :
    ∃j,Recorded I p ans.state.source j ∧ Eligible j I Y p d := by
  cases step with
  | keep same =>
    rw [ok.test legal] at same
    exact absurd (of_decide_eq_true same) gone
  | @splice q l r after_ pivot _ _ run =>
    have found := (ok.read p (Tie.visible_point legal.exposed)).1
    have same := Option.some.inj (pivot.symm.trans found)
    subst q
    exact logged_branch (out:=after_) run legal (absent_pivot ok.legal legal ex gone)

theorem logged_replace {ans : CallResult (Active Y)}
    (run : Direct.Replace a d (a.loc p) L reuse csp ans) (ok : a.Valid) (legal : LegalReplace I d p L)
    (ex : exclusive I) (gone : p∉L) :
    ∃j,Recorded I p ans.state.source j ∧ Eligible j I Y p d := by
  cases run with
  | run select step =>
    obtain ⟨valid,_,loc,_,_⟩ := select.correct ok
    rw [←loc] at step
    exact logged_step step valid legal ex gone

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
