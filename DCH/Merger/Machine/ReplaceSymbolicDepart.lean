module

public import DCH.Merger.Machine.ReplaceSymbolicPacket

import Mathlib.Tactic

/-! One metered FindBridge iteration. The missing-neighbor cases reuse their cursor. Only a nonterminal outcome invokes a bypass lookup. -/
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

def stepCost := cost+8*(Tie.width+6)+32

def inspect (m : Heap) (v : Pair) : TimeM ℕ BridgeMove :=
  ⟨probe.answer (load m v),stepCost⟩

def depart (m : Heap) (v : Pair) (b f : Bool) : TimeM ℕ Pair :=
  if b then do
    let next ← advance m true f v.2
    pure (v.1,next)
  else do
    let next ← advance m false f v.1
    pure (next,v.2)

theorem depart_cost (m : Heap) (v : Pair) (b f : Bool) :
    (depart m v b f).time≤advanceCost := by
  cases b <;> simp only [depart,Bool.false_eq_true,↓reduceIte,TimeM.time_bind,TimeM.time_pure,add_zero]
  · exact advance_cost ..
  · exact advance_cost ..

theorem Placed.depart {b f : Bool} (stored : Placed m s D P h) (valid : inRange_)
    (step : (which_).step=some (b,f)) :
    (Search.depart m (view P st) b f).ret=view P (st.move b f e.jumps) ∧
    (st.move b f e.jumps).Valid e.A.length e.B.length e.gi e.gj := by
  have toward := search_step_towards e.A e.B e.left e.right e.goal valid step
  refine ⟨?_,(st.move_spec valid b f e.jumps toward).1⟩
  obtain ⟨a,ga,ca,bw,gb,cb⟩ := valid
  cases b
  · have can : if f then st.left.atIndex+1<st.left.hi else st.left.lo<st.left.atIndex := by
      have l := ga.1
      have r := ga.2
      cases f <;> simp only [Bool.false_eq_true,↓reduceIte] at toward ⊢ <;> omega
    have same := advance_result stored.mirror stored.aligned stored.left
      stored.rows.left (stored.rows.ldir f) a ca can
    simp only [Search.depart,view,Bool.false_eq_true,↓reduceIte,TimeM.ret_bind,TimeM.ret_pure,
      SearchPosition.move,same]
  · have can : if f then st.right.atIndex+1<st.right.hi else st.right.lo<st.right.atIndex := by
      have l := gb.1
      have r := gb.2
      cases f <;> simp only [Bool.false_eq_true,↓reduceIte] at toward ⊢ <;> omega
    have same := advance_result stored.mirror stored.aligned stored.right
      stored.rows.right (stored.rows.rdir f) bw cb can
    simp only [Search.depart,view,↓reduceIte,TimeM.ret_bind,TimeM.ret_pure,
      SearchPosition.move,same]

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
