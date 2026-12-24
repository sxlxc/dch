module

public import DCH.Merger.Machine.ReplaceSymbolicPorts
public import DCH.Merger.Machine.BridgeFind

import Mathlib.Tactic

/-! Return both shell addresses and read both contact payloads. The specification fixes the actual number of paid cursor moves by the very same execution used in the charging argument. -/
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


def contacts (s : Setting) (m : Heap) (out : ℕ × ℕ) : Point × Point :=
  (point s (fetch m out.1),point s (fetch m out.2))

theorem find (rep : Mirrors m v.heap D s) (ok : Good s D) (rows : P.Rows v.heap)
    (left : Available D s P.lt) (right : Available D s P.rt) (from_ : P.Event v)
    (incl : e.U∪e.V⊆U) (gp : NoThreeCollinear U) :
    ∃k,Find m v.reg (returned P) k ∧ k≤budget e.departed.length ∧
      contacts s m (returned P)=e.finish := by
  have placed : Placed m s D P v.heap := ⟨rep,ok,rows,left,right,⟨v,from_⟩⟩
  obtain ⟨k,run,paid⟩ := placed.find from_
  have last := BridgeCode.ExecutedEnd (e:=e)
  have l := last.1.2.trans_le last.2.2.1
  have r := last.2.2.2.1.2.trans_le last.2.2.2.2.2
  have lp := (rep.payload _ (rows.left _ l).own (left.cell _ l)).2
  have rp := (rep.payload _ (rows.right _ r).own (right.cell _ r)).2
  obtain ⟨leq,req⟩ := e.goal.eq_of_noThree e.result_spec.2.contact
    (fun x hx y hy => (e.left x hx).trans (e.right y hy)) incl gp
  exact ⟨k,run,paid,Prod.ext (lp.trans ((P.l.position l).trans leq))
    (rp.trans ((P.r.position r).trans req))⟩

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
