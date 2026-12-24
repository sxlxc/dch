module

public import DCH.Merger.Machine.ReplaceSymbolicNeighbors
public import DCH.Merger.Machine.BridgeEntry

import Mathlib.Tactic

/-! Two cursor reads, four clipped neighbor reads and both facing divider endpoints supply a complete classifier packet. The actual search position is used only to state correctness. -/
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

structure Placed (m : Heap) (s : Setting) (D : Finset Payload) (P : BridgeCode.Layout e)
    (h : Storage) : Prop where
  mirror : Mirrors m h D s
  aligned : Good s D
  rows : P.Rows h
  left : Available D s P.lt
  right : Available D s P.rt
  start : ∃v : BridgeCode.Mem,P.Event v

abbrev Pair := Cursor × Cursor

def view (P : BridgeCode.Layout e) (st : SearchPosition) : Pair :=
  (cursor P.lt st.left,cursor P.rt st.right)

def load (m : Heap) (v : Pair) : Rows :=
  ![fetch m v.1.addr,fetch m v.2.addr,
    fetch m (adjacent m false false v.1),fetch m (adjacent m false true v.1),
    fetch m (adjacent m true false v.2),fetch m (adjacent m true true v.2),
    fetch m (v.1.gate.getD 0),fetch m (v.2.gate.getD 0)]

theorem pivot (rep : Mirrors m h D s) (valid : t.Valid h) (ok : Available D s tbl)
    (hi : w.atIndex<chain.length) :
    Shows s D (fetch m (cursor tbl w).addr) (chain.node w.atIndex).point := by
  rw [←t.position hi]
  exact rep.payload _ (valid _ hi).own (ok.cell _ hi)

theorem Placed.read (stored : Placed m s D P h) (valid : inRange_) :
    let args := load m (view P st)
    ∀i,Shows s D (args i) (packet left_ right_ (l_).point (r_).point i) := by
  have a := valid.1.2.trans_le valid.2.2.1
  have b := valid.2.2.2.1.2.trans_le valid.2.2.2.2.2
  have x := e.valid.1.2.trans_le e.valid.2.2.1
  have y := e.valid.2.2.2.1.2.trans_le e.valid.2.2.2.2.2
  obtain ⟨_,entry⟩ := stored.start
  intro _ i
  fin_cases i
  · exact pivot stored.mirror stored.rows.left stored.left a
  · exact pivot stored.mirror stored.rows.right stored.right b
  · exact adjacent_shows stored.mirror stored.rows.left stored.left a false
  · exact adjacent_shows stored.mirror stored.rows.left stored.left a true
  · exact adjacent_shows stored.mirror stored.rows.right stored.right b false
  · exact adjacent_shows stored.mirror stored.rows.right stored.right b true
  · change Shows s D (fetch m ((ptr P.l.fence).getD 0)) (l_).point
    rw [entry.leftGate]
    exact stored.mirror.payload _ (stored.rows.left _ x).own (stored.left.cell _ x)
  · change Shows s D (fetch m ((ptr P.r.fence).getD 0)) (r_).point
    rw [entry.rightGate]
    exact stored.mirror.payload _ (stored.rows.right _ y).own (stored.right.cell _ y)

theorem Placed.result (stored : Placed m s D P h) (valid : inRange_) :
    probe.answer (load m (view P st))=which_ := by
  have a := e.A.valid _ (valid.1.2.trans_le valid.2.2.1)
  have b := e.B.valid _ (valid.2.2.2.1.2.trans_le valid.2.2.2.2.2)
  have lr := (e.left _ (upperVertices_subset _ a.vertex)).trans
    (e.right _ (upperVertices_subset _ b.vertex))
  obtain ⟨_,entry⟩ := stored.start
  have mid := entry.divider
  have eq : e.z=((l_).point.1+(r_).point.1)/2 := by linarith
  rw [eq]
  exact stored.aligned.classifier _ (fun i => (stored.read valid i).1) _ _ _ _
    (funext fun i => (stored.read valid i).2) _ _ a b lr

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
