module

public import DCH.Merger.Machine.ReplaceSymbolicWalk

import Mathlib.Tactic

/-! Specialize the complete call log at one setting. The same manager produced by each call is passed to the next, even at a direction change or a priority transfer. -/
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

variable {scale : Scale} {w : State scale} {s : Setting} {out : CallResult (State scale)}
  {loc : LocatorTable} {R : Relation}
local notation "arena_" => (Ultrafilter.toFilter (Scale.filter scale))

local notation "rate_" => Specialized.rate
local notation "first_" => Tie.Book.first I
local notation "before_" => 1+I.left.length+I.right.length
local notation "initial_" => Specialized.rate*(1+I.left.length+I.right.length)
local notation "actual_" => Operations.replace (ops scale) w d (LocatorTable.locate loc p) L
local notation "report_" => Inputs.report I (I.replace d p L)
local notation "newNames_" => Tie.Book.extend (State.serial w) (LocatorTable.locate loc)
  (Inputs.report I (I.replace d p L))

open PaperReplace.Extended (Request finish budget)
variable {cs : List Request} {c : Request} {z : State scale} {last : LocatorTable}
variable {es : List Entry}

def receipt (i : ℕ) (r : CallResult (Concrete s)) : Entry :=
  ⟨i,r.output,r.time,r.peak,r.state.phi,r.state.size⟩

theorem receipt_eq (i : ℕ) (m : s∈out.state.support) :
    receipt (s:=s) i (project out s m)=record i out := by
  obtain ⟨credit,volume,_⟩ := out.state.uniform _ m
  unfold receipt project record
  dsimp only
  rw [credit,volume]

/-- Independent finite-domain executions with no symbolic states in the definition. -/
inductive Replay (s : Setting) : Inputs → Concrete s → (Point → ℕ) → List Request →
    Concrete s → (Point → ℕ) → List Entry → Prop where
  | nil {I : Inputs} {w : Concrete s} {idx : Point → ℕ}
      (domain : I.points⊆s.domain) (ok : Specialized.rep s w I idx) :
      Replay s I w idx [] w idx []
  | cons {I : Inputs} {w : Concrete s} {idx : Point → ℕ} {c : Request}
      {r : CallResult (Concrete s)} {cs : List Request} {z : Concrete s}
      {last : Point → ℕ} {es : List Entry}
      (domain : I.points⊆s.domain) (ok : Specialized.rep s w I idx)
      (legal : LegalReplace I c.side c.pivot c.fresh)
      (read : (Specialized.ops s).read w (idx c.pivot)=some c.pivot)
      (run : (Specialized.ops s).replace w c.side (idx c.pivot) c.fresh r)
      (post : Specialized.Returned s w I (c.apply I) idx c.fresh r)
      (tail : Replay s (c.apply I) r.state
        (Tie.Book.extend w.book.next idx (I.report (c.apply I))) cs z last es) :
      Replay s I w idx (c::cs) z last (receipt (s:=s) (idx c.pivot) r::es)

theorem Walk.replay (trace : Walk scale I w loc cs z last es) (m : s∈z.support) :
    ∃a : s∈w.support,Replay s I (w.view s a) loc.locate cs (z.view s m) last.locate es := by
  induction trace with
  | nil ready =>
    obtain ⟨domain,valid⟩ := ready.members s m
    exact ⟨m,.nil domain valid⟩
  | @cons I w loc c r cs z last es ready edit run _ ih =>
    obtain ⟨b,tail⟩ := ih m
    obtain ⟨fresh,a,call⟩ := run s b
    obtain ⟨domain,valid⟩ := ready.members s a
    have post := Specialized.replace_correct domain (fits domain fresh) ready.legal valid edit call
    refine ⟨a,?_⟩
    rw [←receipt_eq _ b]
    apply Replay.cons domain valid edit (Specialized.read domain valid edit.exposed).1 call post
    rw [(w.uniform s a).2.2]
    exact tail

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
