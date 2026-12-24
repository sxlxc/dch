module

public import DCH.Merger.Machine.ReplaceSymbolicImage

import Mathlib.Tactic

/-! A bounded first-hit traversal of the concrete linked bypass list. Each visited link and pointer test is charged. The target can be outside the current search window. -/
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

def seek (m : Heap) (i : ℕ) : ℕ → Option ℕ → TimeM ℕ (Option ℕ)
  | 0,_ => ⟨none,1⟩
  | _+1,none => ⟨none,2⟩
  | n+1,some p =>
    if lookup m p 0=some i then ⟨lookup m p 1,5⟩ else do
      TimeM.tick 5
      seek m i n (lookup m p 2)

theorem seek_cost (m : Heap) (i n : ℕ) (head : Option ℕ) : (seek m i n head).time≤5*n+2 := by
  induction n generalizing head with
  | zero => exact Nat.le_succ 1
  | succ n ih =>
    cases head with
    | none => change 2≤_;omega
    | some p =>
      have b := ih (lookup m p 2)
      rw [seek]
      split
      · change 5≤_
        omega
      simp only [TimeM.time_bind,TimeM.time_tick]
      omega

theorem seek_result (rep : Mirrors m h D s) (i : ℕ) (ok : Directory h arcs) (cap : arcs.length≤n) :
    (seek m i n (ptr (firstArc arcs))).ret=(targetCell i arcs).map Cell.addr := by
  induction ok generalizing n with
  | nil => cases n <;> rfl
  | cons a as src dst nxt _ _ ih =>
    cases n with
    | zero => simp at cap
    | succ n =>
      change (seek m i (n+1) (some a.row)).ret=_
      have entry : lookup m a.row 0=some a.source := rep.link _ _ _ src
      have target : lookup m a.row 1=some a.target := rep.link _ _ _ dst
      have later := rep.link _ _ _ nxt
      by_cases eq : a.source=i
      · simp only [seek,entry,eq,↓reduceIte,target,targetCell,Option.map_some,Arc.target]
      simp only [seek,entry,Option.some.injEq,eq,↓reduceIte,later,TimeM.ret_bind,
        targetCell]
      exact ih (Nat.le_of_succ_le_succ cap)

def checkCost := fee xTest+2*(Tie.width+4)+4

def clip (m : Heap) (f : Bool) (near bound : ℕ) : Option ℕ → TimeM ℕ ℕ
  | none => ⟨near,1⟩
  | some q =>
    let a := fetch m q
    let b := fetch m bound
    let outside := if f then before b a else before a b
    ⟨if outside then near else q,checkCost⟩

theorem clip_cost (m : Heap) (f : Bool) (x y : ℕ) (o : Option ℕ) :
    (clip m f x y o).time≤checkCost := by
  cases o
  · change 1≤_
    unfold checkCost
    omega
  · exact le_rfl

theorem clip_result {f : Bool} {a b : Cell} {j : Option Cell}
    (rep : Mirrors m h D s) (ok : Good s D) (bound : HasPayload h b)
    (typed : ∀c∈j,HasPayload h c) (bmem : b.point∈D.image (point s))
    (jmem : ∀c∈j,c.point∈D.image (point s)) :
    (clip m f a.addr b.addr (j.map Cell.addr)).ret=(selected f a b j).addr := by
  cases j with
  | none => rfl
  | some c =>
    obtain ⟨mc,ec⟩ := rep.payload _ (typed c rfl) (jmem c rfl)
    obtain ⟨mb,eb⟩ := rep.payload _ bound bmem
    cases f <;> simp [clip,BridgeCode.selected,apply_ite Cell.addr,ok.order _ mc _ mb,ok.order _ mb _ mc,eb,ec]

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
