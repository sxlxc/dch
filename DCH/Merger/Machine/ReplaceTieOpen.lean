module

public import DCH.Merger.Machine.ReplaceTieSetting

import Mathlib.Tactic

/-! The caller supplies two ordinary canonical chains. The inner run receives the costed framed lists. Trim only the initial reply and retain the same manager for the next call. -/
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


namespace Direct.Specialized
open Tie
open PaperReplace.Extended (lift_bound)
open PaperReplace.Extended.Adapter
open Labelled (Manager Allowed Managed)
variable {Y : Inputs} {R : Finset Point} {f : Rim.Frame}

variable {s : Setting} {v : Manager s.inner} {name : Point → ℕ} {ans : CallResult (Manager s.inner)}
local notation "before_" => Rim.Frame.pad (Setting.outer s) I
local notation "after_" => Rim.Frame.pad (Setting.outer s) (I.replace d p L)
local notation "fits_" => LE.le I.points (Setting.domain s)
local notation "fitsNext_" => LE.le (Inputs.points (I.replace d p L)) (Setting.domain s)
local notation "origin_" => Tie.Book.first I
local notation "fresh_" => Tie.Book.extend (Tie.Book.next (Manager.book v)) name (Inputs.report I (I.replace d p L))

theorem create_total (h : fits_) (ok : I.Legal) : ∃ans,(ops s).create I.left I.right ans := by
  obtain ⟨raw,run⟩ := Labelled.create s.cover (allowed h ok)
  refine ⟨_,raw,?_,rfl⟩
  rw [(entry _ _).1]
  exact run

structure Created (s : Setting) (I : Inputs) (ans : CallResult (Manager s.inner)) : Prop where
  valid : rep s ans.state I (Tie.Book.first I)
  output : ans.output=I.visible.map (Tie.Book.first I)
  counter : ans.state.book.next=Tie.Book.initialCount I
  cost : ans.time+ans.state.phi≤rate*(1+I.left.length+I.right.length)
  peak : ans.peak≤rate*(1+I.left.length+I.right.length)

private theorem combined {k a b t φ p n g j m : ℕ}
    (time : t+φ≤k*(1+a+b)) (peak : p≤k*(1+a+b))
    (held : n≤10476*(1+a+b)) (input : g=20*(a+b)+108)
    (output : j=12*m+18) (length : m≤a+b) :
    t+(g+j)+φ≤(k+11000)*(1+a+b) ∧ p+n+(g+j)≤(k+11000)*(1+a+b) := by
  rw [Nat.add_mul]
  constructor <;> omega

theorem create_correct (h : fits_) (ok : I.Legal) (run : (ops s).create I.left I.right ans) :
    Created s I ans := by
  obtain ⟨raw,exec,rfl⟩ := run
  rw [(entry _ _).1] at exec
  have done := Labelled.Create.correct s.cover (allowed h ok) exec
  have output := done.output
  let idx := Tie.Book.extend 0 (fun _ => 0) (before_).visible
  change raw.output=(before_).visible.map idx at output
  have e := congrArg (fun xs => xs.map idx) (s.bracket.visible h)
  have stripped := trim_exact s.outer I.visible idx
  rw [←output.trans e] at stripped
  have names : ∀q∈I.visible,origin_ q=idx q := fun _ m => (Tie.Book.framed s.bracket h m).symm
  have agreement := List.map_congr_left names
  have bill := done.cost.trans (lift_bound _ _ _)
  have space := done.peak.trans (lift_bound _ _ _)
  have current := done.rep.size.trans (lift_bound _ _ _)
  obtain ⟨cost,limit⟩ := combined bill space current (entry s.outer I).2 stripped.2 (Creation.visible_length I)
  have factor := Nat.mul_le_mul_right (1+I.left.length+I.right.length) bounds.1
  exact ⟨⟨idx,done.rep,names⟩,stripped.1.trans agreement.symm,done.counter.trans
    (Tie.Book.framed_count s.bracket h),cost.trans factor,limit.trans factor⟩

end Direct.Specialized

end DCH.Merger.Physical.PaperReplace
