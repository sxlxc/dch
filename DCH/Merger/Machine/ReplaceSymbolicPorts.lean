module

public import DCH.Merger.Machine.ReplaceSymbolicProbeWalk
public import DCH.Merger.Machine.BridgeFind

import Mathlib.Tactic

/-! Open both windows using the two input cursors, the source headers and the four bypass heads. Return the final two shell addresses. -/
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

variable {v : BridgeCode.Mem}


def entry (m : Heap) (regs : BridgeCode.Reg → Word) : TimeM ℕ Pair :=
  let l := (ptr (regs 0)).getD 0
  let r := (ptr (regs 1)).getD 0
  let low := (lookup m ((ptr (regs 16)).getD 0) 1).getD 0
  let high := (lookup m ((ptr (regs 17)).getD 0) 8).getD 0
  ⟨(⟨l,some l,low,l,ptr (regs 24),ptr (regs 25)⟩,
    ⟨r,some r,r,high,ptr (regs 26),ptr (regs 27)⟩),24⟩

theorem entry_result (rep : Mirrors m v.heap D s) (from_ : P.Event v) :
    (entry m v.reg).ret=view P e.start := by
  obtain ⟨i,li,lo⟩ := from_.leftEnd
  obtain ⟨j,rj,hi⟩ := from_.rightEnd
  have l₀ : v.reg 24=firstArc (P.lt.arcs false) := from_.leftTables false
  have l₁ : v.reg 25=firstArc (P.lt.arcs true) := from_.leftTables true
  have r₀ : v.reg 26=firstArc (P.rt.arcs false) := from_.rightTables false
  have r₁ : v.reg 27=firstArc (P.rt.arcs true) := from_.rightTables true
  simp only [entry,from_.left,from_.right,li,rj,l₀,l₁,r₀,r₁,ptr,Option.getD_some,
    rep.link _ _ _ lo,rep.link _ _ _ hi,view,cursor,from_.leftGate,from_.rightGate,
    from_.leftTip,from_.rightTip]

inductive Find (m : Heap) (regs : BridgeCode.Reg → Word) : ℕ × ℕ → ℕ → Prop where
  | done {final : Pair} {k : ℕ} (run : Walk m (entry m regs).ret final k) :
      Find m regs (final.1.addr,final.2.addr) ((entry m regs).time+k+3)

theorem Find.unique {regs : BridgeCode.Reg → Word} {out other : ℕ × ℕ} {j k : ℕ}
    (run : Find m regs out j) (also : Find m regs other k) : out=other ∧ j=k := by
  cases run with
  | done one =>
    cases also with
    | done two =>
      obtain ⟨rfl,rfl⟩ := one.unique two
      exact ⟨rfl,rfl⟩

def returned (P : BridgeCode.Layout e) :=
  ((P.l.cell e.result.final.left.atIndex).addr,(P.r.cell e.result.final.right.atIndex).addr)

def budget (n : ℕ) := 24+perTest*(n+1)+3

theorem Placed.find (stored : Placed m s D P v.heap) (from_ : P.Event v) :
    ∃k,Find m v.reg (returned P) k ∧ k≤budget e.departed.length := by
  obtain ⟨k,walk,paid⟩ := stored.walk e.valid e.result_spec.1
  rw [←entry_result stored.mirror from_] at walk
  rw [e.result_spec.2.tests] at paid
  refine ⟨_,Find.done walk,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (by simpa only [ExecutedSearch.departed,List.length_map] using paid) 24) 3

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
