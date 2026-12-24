module

public import DCH.Merger.Machine.ReplaceSymbolicDepart

import Mathlib.Tactic

/-! A loop with no lengths, candidate indices or target contacts on its input. The termination proof uses the strictly shrinking reference windows. The per-test bound charges the path actually taken. -/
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

variable {e : ExecutedSearch} {P : BridgeCode.Layout e} {st : SearchPosition}
local notation "inRange_" => SearchPosition.Valid st (SearchChain.length (ExecutedSearch.A e)) (SearchChain.length (ExecutedSearch.B e)) (ExecutedSearch.gi e) (ExecutedSearch.gj e)
local notation "l_" => BridgeCode.Tape.cell (BridgeCode.Layout.l P) (Window.atIndex (SearchPosition.left (ExecutedSearch.start e)))
local notation "r_" => BridgeCode.Tape.cell (BridgeCode.Layout.r P) (Window.atIndex (SearchPosition.right (ExecutedSearch.start e)))
local notation "left_" => SearchChain.node (ExecutedSearch.A e) (Window.atIndex (SearchPosition.left st))
local notation "right_" => SearchChain.node (ExecutedSearch.B e) (Window.atIndex (SearchPosition.right st))
local notation "which_" => Merger.direction left_ right_ (ExecutedSearch.z e)

inductive Walk (m : Heap) : Pair → Pair → ℕ → Prop where
  | stop {v : Pair} (done : (inspect m v).ret.step=none) :
      Walk m v v ((inspect m v).time+2)
  | more {v t : Pair} {b f : Bool} {k : ℕ}
      (step : (inspect m v).ret.step=some (b,f))
      (tail : Walk m (depart m v b f).ret t k) :
      Walk m v t ((inspect m v).time+2+(depart m v b f).time+k)

theorem Walk.unique {v t u : Pair} {k j : ℕ} (a : Walk m v t k) (b : Walk m v u j) :
    t=u ∧ k=j := by
  induction a generalizing u j with
  | stop done =>
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | more step => simp [done] at step
  | more step _ ih =>
    cases b with
    | stop done => simp [done] at step
    | more other tail =>
      rw [step] at other
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj other)
      obtain ⟨eq,eq'⟩ := ih tail
      exact ⟨eq,congrArg (_+·) eq'⟩

def perTest := stepCost+2+advanceCost

theorem Placed.walk (stored : Placed m s D P h) (valid : inRange_) {fuel : ℕ} {res : SearchResult}
    (trace : bridgeLoop e.A e.B e.z e.jumps fuel st=some res) :
    ∃k,Walk m (view P st) (view P res.final) k ∧ k≤perTest*res.tests := by
  induction fuel generalizing st res with
  | zero => simp [bridgeLoop] at trace
  | succ fuel ih =>
    let chosen := Merger.direction (e.A.node st.left.atIndex) (e.B.node st.right.atIndex) e.z
    have act : (inspect m (view P st)).ret=chosen := stored.result valid
    rw [bridgeLoop] at trace
    cases move : chosen.step with
    | none =>
      unfold chosen at move act
      rw [move] at trace
      cases trace
      refine ⟨_,.stop (by rw [act,move]),?_⟩
      change stepCost+2≤perTest*1
      rw [Nat.mul_one]
      exact Nat.le_add_right ..
    | some next =>
      obtain ⟨side,f⟩ := next
      unfold chosen at move act
      rw [move] at trace
      obtain ⟨advance,after⟩ := stored.depart valid move
      let u := st.move side f e.jumps
      cases hres : bridgeLoop e.A e.B e.z e.jumps fuel u with
      | none => simp [u] at hres; simp [hres] at trace
      | some tail =>
        simp only [u] at hres
        simp [hres] at trace
        subst res
        obtain ⟨k,walk,paid⟩ := ih after hres
        rw [←advance] at walk
        refine ⟨_,.more (by rw [act,move]) walk,?_⟩
        have fee := depart_cost m (view P st) side f
        change stepCost+2+(Search.depart m (view P st) side f).time+k≤perTest*(tail.tests+1)
        rw [Nat.mul_succ,add_comm _ perTest]
        exact Nat.add_le_add (Nat.add_le_add_left fee _) paid

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
