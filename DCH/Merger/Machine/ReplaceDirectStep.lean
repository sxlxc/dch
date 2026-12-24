module

public import DCH.Merger.Machine.ReplaceDirectEntry

import Mathlib.Tactic

/-! Correctness of every step and existence of an execution from a legal input. The only range requirement is the pair of bracketing guards when the pivot goes away. -/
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

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

variable {out : CallResult (Model (I.replace d p L) d X)}
local notation "inside_" => Model.InRange w p L
local notation "updated_" => Post w p L reuse csp out (branchRate csp)

theorem Post.finish (post : updated_) (handle : ℕ) :
    Returned w L csp (w.finish handle L reuse out) := by
  have input := (Metered.entry_spec w.source.heap d handle L reuse).2
  have small : w.setup handle L reuse≤15*L.length+14 := by
    rw [Model.setup,Model.test_time]
    omega
  refine ⟨post.valid,post.read,post.report,post.preserved,post.events,?_,?_,post.size⟩
  · have bound := post.bill
    simp only [Model.finish,stepRate,Nat.add_mul]
    omega
  · have bound := post.scratch
    simp only [Model.finish,stepSpace,Nat.add_mul]
    omega

namespace Model

theorem Valid.keep (ok : w.Valid) (handle : ℕ) (L : List Point) (csp : ℕ) :
    Returned w L csp (w.keep handle L) := by
  refine ⟨ok,ok.locators,by rw [Retained.no_report];rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_,ok.size⟩
  · simp only [Model.keep,test_time,stepRate,Nat.add_mul,List.length_nil]
    omega
  · have bound := ok.size
    simp only [Model.keep,stepSpace,Nat.add_mul]
    omega

theorem Step.correct {U : Inputs} {ans : CallResult (Model U d X)}
    (step : w.Step (w.loc p) L reuse csp ans)
    (ok : w.Valid) (legal : changes_) (gp : GeneralPosition I.points)
    (gp' : GeneralPosition (J).points) (ex : exclusive I) (ex' : exclusive (J)) :
    U=(J) ∧ Returned w L csp ans := by
  cases step with
  | keep same =>
    rw [ok.test legal] at same
    have eq := Solo.retain_one ok.legal legal (of_decide_eq_true same)
    exact ⟨by rw [eq,Retained.unchanged],ok.keep ..⟩
  | @splice q l r after_ pivot _ _ run =>
    have found := (ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
    have same := Option.some.inj (pivot.symm.trans found)
    subst q
    exact ⟨rfl,(run.correct ok legal gp gp' ex ex').finish _⟩

theorem Valid.total (ok : w.Valid) (legal : changes_)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : inside_)
    (policy : ∀q∈L,∀i,reuse q=some i → (bases_).owns I q i) (large : 125≤csp) :
    ∃ans : CallResult (Model (J) d X),w.Step (w.loc p) L reuse csp ans := by
  have read := (ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
  have test := ok.test legal
  by_cases keep : p∈L
  · have unchanged : (J)=I :=
      (congrArg (I.replace d p) (Solo.retain_one ok.legal legal keep)).trans (Retained.unchanged I d p)
    rw [unchanged]
    exact ⟨_,.keep (by simpa only [keep,decide_true] using test)⟩
  obtain ⟨lo,hi,range⟩ := inside keep
  obtain ⟨out,run⟩ := ok.branch legal (absent_pivot ok.legal legal ex keep) gp gp' ex ex' range large policy
  exact ⟨_,.splice read (by simpa only [keep,decide_false] using test)
    (Metered.entry_spec _ _ _ _ _).1 run⟩

end Model

end Direct

end DCH.Merger.Physical.PaperReplace
