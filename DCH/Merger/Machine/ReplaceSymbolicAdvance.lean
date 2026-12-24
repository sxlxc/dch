module

public import DCH.Merger.Machine.ReplaceSymbolicCursor

import Mathlib.Tactic

/-! Cursor advance implements the paper's move rule, including an absent jump or a jump beyond the current window. The lookup is a bounded walk through actual pointer records. -/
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

def install (c : Cursor) (f : Bool) (near_ dest : ℕ) : Cursor :=
  if f then {c with addr:=dest,low:=near_} else {c with addr:=dest,high:=near_}

def advance (m : Heap) (side f : Bool) (c : Cursor) : TimeM ℕ Cursor := do
  TimeM.tick 14
  let next := adjacent m side f c
  let jump ← seek m c.addr 12 (if f then c.front else c.back)
  let dest ← clip m f next (if f then c.high else c.low) jump
  pure (install c f next dest)

def advanceCost := 14+62+checkCost

theorem advance_cost (m : Heap) (side f : Bool) (c : Cursor) :
    (advance m side f c).time≤advanceCost := by
  simp only [advance,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,add_zero]
  unfold advanceCost
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add (seek_cost ..) (clip_cost ..)) _

theorem install_cursor
    (can : if f then w.atIndex+1<w.hi else w.lo<w.atIndex) :
    let v := w.move f (jumps side w.atIndex f)
    install (cursor tbl w) f (t.cell (if f then w.atIndex+1 else w.atIndex-1)).addr
      (t.cell v.atIndex).addr = cursor tbl v := by
  cases f
  · have pos : 0<w.atIndex := lt_of_le_of_lt (Nat.zero_le w.lo) can
    simp [install,cursor,Window.move]
  · simp [install,cursor,Window.move]

theorem advance_result (rep : Mirrors m h D s) (ok : Good s D)
    (available : Available D s tbl) (valid : t.Valid h)
    (dir : Directory h (tbl.arcs f)) (hi : w.Inside w.atIndex) (cap : w.hi≤chain.length)
    (can : if f then w.atIndex+1<w.hi else w.lo<w.atIndex) :
    (advance m side f (cursor tbl w)).ret=cursor tbl (w.move f (jumps side w.atIndex f)) := by
  let k := if f then w.hi-1 else w.lo
  have bd : k<chain.length := by
    have a := hi.1
    have b := hi.2
    unfold k
    split <;> omega
  have inside := hi.2.trans_le cap
  have table : (if f then (cursor tbl w).front else (cursor tbl w).back)=ptr (firstArc (tbl.arcs f)) :=
    by cases f <;> rfl
  have end_ : (if f then (cursor tbl w).high else (cursor tbl w).low)=(t.cell k).addr :=
    by unfold k;cases f <;> rfl
  have cur : (cursor tbl w).addr=(t.cell w.atIndex).addr := rfl
  simp only [advance,TimeM.ret_bind,TimeM.ret_pure]
  rw [table,cur,end_,adjacent_index rep valid hi cap can,seek_result rep _ dir (tbl.fits _)]
  rw [clip_result rep ok (valid k bd).own (fun _ hp => dir.target_cell hp)
    (available.cell k bd) (available.bypass _ inside f)]
  rw [tbl.raw_selected _ _ _ inside k bd]
  exact (congrArg (fun c : Cell => install (cursor tbl w) f
    (t.cell (if f then w.atIndex+1 else w.atIndex-1)).addr c.addr)
    (BridgeCode.selected_index t tbl w f hi cap can)).trans (install_cursor can)

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
