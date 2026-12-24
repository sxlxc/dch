module

public import DCH.Merger.Machine.ReplaceSymbolicAdvance

import Mathlib.Tactic

/-! Read the cursor and both neighbors through the clipped links. Missing neighbors return the cursor, as required by the classifier. -/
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

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}

open Tie (Boundary Level PairForm)
open Perturb (HasSign)
variable {N : ℕ}

open Tie (Field Kind Payload)
variable {M : ℕ}

namespace Search
open BridgeCode (Rules classifier)
variable {D E : Finset Payload} {a b : Payload}

open FingerTree.Code SourceSplice
open BridgeCode (Position Directory Arc targetCell firstArc clipped selected)
variable {q : Cell} {h : Storage}

variable {m : Heap} {arcs : List Arc} {i n : ℕ}

variable {U : Finset Point} {chain : SearchChain U} {side f : Bool} {jumps : Bypasses}
  {t : BridgeCode.Tape chain side} {tbl : BridgeCode.Tables t jumps} {w : Window}

def Shows (s : Setting) (D : Finset Payload) (r : Payload) (q : Point) :=
  r∈D ∧ point s r=q

theorem Available.all (ok : Available D s tbl) {q : Point} (v : q∈upperVertices U) :
    q∈D.image (point s) := by
  obtain ⟨j,hj,eq⟩ := chain.all q v
  rw [←eq,←t.position hj]
  exact ok.cell _ hj

theorem valid_clip {x : Position} (valid : x.Valid h) (side : Bool) (gate : Word) :
    (∀c∈(clipped x side gate).prev,HasPayload h c) ∧
    (∀c∈(clipped x side gate).next,HasPayload h c) := by
  by_cases e : Word.ptr x.point.addr=gate
  · cases side <;> simp only [BridgeCode.clipped,e,↓reduceIte,Bool.false_eq_true,
      Option.not_mem_none,IsEmpty.forall_iff]
    · exact ⟨valid.pred,fun _ => trivial⟩
    · exact ⟨fun _ => trivial,valid.succ⟩
  · simpa only [BridgeCode.clipped,e,↓reduceIte] using And.intro valid.pred valid.succ

theorem adjacent_shows (rep : Mirrors m h D s) (valid : t.Valid h)
    (ok : Available D s tbl) (hi : w.atIndex<chain.length) (f : Bool) :
    let n := chain.node w.atIndex
    Shows s D (fetch m (adjacent m side f (cursor tbl w)))
      ((if f then n.next else n.prev).getD n.point) := by
  let p := clipped (t.raw w.atIndex) side t.fence
  have base := valid _ hi
  have node : p.model.Valid U := (t.model _ hi).symm ▸ chain.valid _ hi
  have stored := valid_clip base side t.fence
  have direction : ∀c∈(if f then p.next else p.prev),
      HasPayload h c ∧ c.point∈upperVertices U := by
    intro c hc
    cases f with
    | false =>
      have e : p.model.prev=some c.point := congrArg (Option.map Cell.point) (show p.prev=some c from hc)
      have near := node.prev_ok
      rw [e] at near
      exact ⟨stored.1 _ hc,near.1⟩
    | true =>
      have e : p.model.next=some c.point := congrArg (Option.map Cell.point) (show p.next=some c from hc)
      have near := node.next_ok
      rw [e] at near
      exact ⟨stored.2 _ hc,near.2.1⟩
  let chosen := if f then p.next else p.prev
  have same : (if f then (chain.node w.atIndex).next else (chain.node w.atIndex).prev) =
      chosen.map Cell.point := by
    rw [←t.model _ hi]
    cases f <;> rfl
  dsimp only
  rw [same,near (g:=t.fence) rep base rfl rfl,←t.position hi]
  change Shows s D (fetch m (chosen.getD (t.cell w.atIndex)).addr)
    ((chosen.map Cell.point).getD (t.cell w.atIndex).point)
  cases e : chosen with
  | none => exact rep.payload _ base.own (ok.cell _ hi)
  | some c =>
    have v := direction _ e
    exact rep.payload _ v.1 (ok.all v.2)

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
