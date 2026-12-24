module

public import DCH.Merger.Machine.ReplaceSymbolicJump

import Mathlib.Tactic

/-! Each cursor keeps a current shell, two inclusive bounds, the cut shell and the two bypass heads. All of these fields are pointers. Indices occur only in the interpretation. -/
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

structure Cursor where
  addr : ℕ
  gate : Option ℕ
  low : ℕ
  high : ℕ
  back : Option ℕ
  front : Option ℕ

def cursor (tbl : BridgeCode.Tables t jumps) (w : Window) : Cursor :=
  ⟨(t.cell w.atIndex).addr,ptr t.fence,(t.cell w.lo).addr,(t.cell (w.hi-1)).addr,
    ptr (firstArc (tbl.arcs false)),ptr (firstArc (tbl.arcs true))⟩

def adjacent (m : Heap) (side f : Bool) (c : Cursor) : ℕ :=
  if side≠f ∧ some c.addr=c.gate then c.addr
  else (lookup m c.addr (if f then 1 else 8)).getD c.addr

theorem gate_eq (i : ℕ) (z : Word) : some i=ptr z ↔ Word.ptr i=z := by
  cases z <;> simp [ptr]

theorem near {x : Position} {g : Word} {c : Cursor}
    (rep : Mirrors m h D s) (valid : x.Valid h) (cur : c.addr=x.point.addr) (cut : c.gate=ptr g)
    (side f : Bool) :
    adjacent m side f c=((if f then (clipped x side g).next else
      (clipped x side g).prev).getD x.point).addr := by
  have front := rep.link _ _ _ valid.after_
  have back := rep.link _ _ _ valid.before
  have opt (o : Option Cell) :
      (ptr (BridgeCode.word o)).getD x.point.addr=(o.getD x.point).addr := by cases o <;> rfl
  by_cases eq : Word.ptr x.point.addr=g <;> cases side <;> cases f <;>
    simp [adjacent,cur,cut,gate_eq,eq,BridgeCode.clipped,front,back,opt]

theorem adjacent_index (rep : Mirrors m h D s) (valid : t.Valid h)
    (hi : w.Inside w.atIndex) (cap : w.hi≤chain.length)
    (can : if f then w.atIndex+1<w.hi else w.lo<w.atIndex) :
    adjacent m side f (cursor tbl w) =
      (t.cell (if f then w.atIndex+1 else w.atIndex-1)).addr := by
  have now := hi.2.trans_le cap
  rw [near (g:=t.fence) rep (valid _ now) rfl rfl]
  cases f
  · have pos : 0<w.atIndex := lt_of_le_of_lt (Nat.zero_le w.lo) can
    simp only [Bool.false_eq_true,↓reduceIte,t.prev _ now pos,Option.getD_some]
  · simp only [↓reduceIte,t.next _ now (lt_of_lt_of_le can cap),Option.getD_some]

structure Available (D : Finset Payload) (s : Setting) (tbl : BridgeCode.Tables t jumps) : Prop where
  cell : ∀i,i<chain.length → (t.cell i).point∈D.image (point s)
  bypass : ∀i,i<chain.length → ∀f,∀p∈targetCell (t.cell i).addr (tbl.arcs f),p.point∈D.image (point s)

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
