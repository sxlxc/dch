module

public import DCH.Merger.Machine.ReplaceTieReturn

import Mathlib.Tactic

/-! Totality and correctness of labelled replacement from an issued locator, with no general-position, disjointness or ownership assumptions on the public edit. -/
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


namespace Direct.Labelled
open Seeding Rim Tie
open PaperReplace.Extended (Domain)
open Bordered (State)
variable {f : Rim.Frame} {R H K : Finset Point} {Y : Inputs} {C : Tie.Coding R}
  {w z : Bordered.State f} {loc next : LocatorTable} {a b : Tie.Mark}
  {ms : List Tie.Mark}

variable {b0 b1 : Core f} {out : CallResult (Core f)} {raw : CallResult (Bordered.State f)}
local notation "home_" => Tie.Coding.paint C H I
local notation "new_" => Tie.Coding.paint C K Y
local notation "stock_" => Tie.Coding.domain C

local notation "mid_" => Tie.prepare I H d p
local notation "last_" => Tie.retire (Tie.prepare I H d p) d p
local notation "during_" => Tie.Coding.paint C (Tie.prepare I H d p) I
local notation "return_" => Tie.Coding.paint C (Tie.retire (Tie.prepare I H d p) d p) (I.replace d p L)
local notation "init_" => Tie.Coding.top C I H p
local notation "target_" => Tie.Coding.top C I (Tie.prepare I H d p) p
local notation "held_" => Tie.Coding.top C (I.replace d p L) (Tie.retire (Tie.prepare I H d p) d p) p
local notation "step_" => LegalReplace I d p L

variable {gate : Gate f}
local notation "handle_" => LocatorTable.locate loc (Tie.Coding.top C I H p)
local notation "needs_" => leader I H p≠d

variable {v u : Manager f} {name : Point → ℕ} {ans : CallResult (Manager f)}
local notation "scope_" => Tie.Book.scope I
local notation "refs_" => LocatorTable.locate loc ∘ Tie.Coding.top C I H
local notation "rep_" => Managed C v I name
local notation "newName_" => Tie.Book.extend (Tie.Book.next (Manager.book v)) name (Inputs.report I (I.replace d p L))
local notation "origin_" => Tie.Book.extend 0 (fun _ => 0) (Inputs.visible I)

local notation "ready_" => Tie.Book.Issued (Manager.book v) (Tie.Book.scope I) name refs_
local notation "patched_" => Patched C (Manager.core v) I (I.replace d p L) H last_ p L loc next out
local notation "sent_" => Tie.Book.release (Core.value (CallResult.state out))
  (Manager.book v) (name p) p (CallResult.output out)
local notation "returned_" => publish v (name p) p L out

private theorem same_bound {size a b φ : ℕ} (k : ℕ)
    (held : size≤1164*(1+a+b)) :
    9+2+φ≤φ+(k+2400)*(1+1+0) ∧ size+12≤(k+2400)*(1+a+b+1) := by
  rw [Nat.add_mul,Nat.add_mul]
  constructor <;> omega

theorem keep_correct (ready : rep_) :
    Returned C v I I name [p] (keep v (name p) [p]) := by
  obtain ⟨work,peak⟩ := same_bound (φ:=v.phi) patchRate ready.size
  refine ⟨?_,?_,?_,?_,?_,peak⟩
  · rw [Retained.no_report,Tie.Book.extend];exact ready
  · rw [Retained.no_report];rfl
  · rw [Retained.no_report];rfl
  · exact fun _ m _ => Tie.Book.same_name m
  · simp only [keep,entry_time]
    exact work

theorem Replace.correct (h : f.Suitable stock_) (ok : Allowed R I) (ready : rep_)
    (edit : step_) (after : Allowed R (J)) (run : Replace C v d (name p) L ans) :
    Returned C v I (J) name L ans := by
  obtain ⟨H,loc,bits,s,links⟩ := ready
  have found := entry_value ok edit (C:=C) (H:=H) (loc:=loc) (v:=v) links
  cases run with
  | same lookup =>
    rw [found,Option.some.injEq,Prod.mk.injEq] at lookup
    have eq := Solo.retain_one ok.legal edit (of_decide_eq_true (Prod.mk.inj lookup.2).2)
    rw [eq,Retained.unchanged]
    exact keep_correct ⟨H,loc,bits,s,links⟩
  | @edit q ref out lookup action =>
    rw [found,Option.some.injEq,Prod.mk.injEq] at lookup
    obtain ⟨eq,pair⟩ := lookup
    obtain ⟨pointer,gone⟩ := Prod.mk.inj pair
    subst q ref
    have remove := of_decide_eq_false gone
    obtain ⟨next,post⟩ := action.correct h ok bits s edit after remove
    exact patched_return h ok bits s links edit after remove post

theorem call (h : f.Suitable stock_) (ok : Allowed R I) (ready : rep_)
    (edit : step_) (after : Allowed R (J)) :
    ∃ans,Replace C v d (name p) L ans ∧ Returned C v I (J) name L ans := by
  obtain ⟨ans,run⟩ := replace h ok ready edit after
  exact ⟨ans,run,run.correct h ok ready edit after⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
