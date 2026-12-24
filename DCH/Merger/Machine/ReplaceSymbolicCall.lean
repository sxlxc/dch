module

public import DCH.Merger.Machine.ReplaceSymbolicArrange

import Mathlib.Tactic

/-! A complete search and installation on tagged rows. The charged native search, symbolic execution and reference heap commit all use the same execution record. -/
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


open BridgeCode (Reg Saved SavedRows headReg savedArcs savedLookups Origin FromEvent Launched
  FacingRow fullTables face_contiguous facing_row rawSound chainL chainR searchCost)
open BridgeCode.RequestHeap (World commit commit_frame)
variable {W : World} {x y : Point} {bank : Bool → List BridgeCode.Saved} {rev : Bool}
  {xs ys : List Cell} {es : List BridgeCode.Saved}

local notation "ls_" => List.toFinset (Inputs.side Y rev)
local notation "rs_" => List.toFinset (Inputs.side Y (!rev))
local notation "headL_" => RequestHeap.World.xs W rev
local notation "headR_" => RequestHeap.World.xs W (!rev)
local notation "tabL_" => RequestHeap.World.bank W rev
local notation "tabR_" => RequestHeap.World.bank W (!rev)
local notation "origin_" => Origin e ls_ rs_ x y (savedLookups ls_ rs_ x y tabL_ tabR_)
variable {l r : Cell}

variable {args : Args}


def Called (W : World) (s : Setting) (D : Finset Payload) (v : BridgeCode.Mem)
    (m : Heap) (args : Args) (e : ExecutedSearch) (out : ℕ × ℕ) (m' : Heap) (k : ℕ) : Prop :=
  Invoke m v.reg args out m' k ∧ k≤factor*searchCost e.departed.length ∧
    contacts s m out=e.finish ∧
    Mirrors m' (commit W.loc v.heap (some e)) D s ∧
    lookup m' (W.loc e.finish.2) 5=some (W.loc e.finish.1) ∧ m'.keys=m.keys

theorem call (rep : Mirrors m v.heap D s) (ok : Good s D) (ready : W.Ready v)
    (all_ : Complete Y W) (sub : Y.points⊆D.image (point s)) (gp : NoThreeCollinear Y.points)
    (supplied : Supplied Y W e args) : ∃out m' k,Called W s D v m args e out m' k := by
  obtain ⟨incl,P,layout⟩ := arrange ready all_ sub supplied
  obtain ⟨k,run,paid,result⟩ := find (v:=⟨wire v.reg args,v.heap⟩) rep ok
    layout.rows layout.left layout.right layout.ports incl gp
  have last := BridgeCode.ExecutedEnd (e:=e)
  have l := last.1.2.trans_le last.2.2.1
  have r := last.2.2.2.1.2.trans_le last.2.2.2.2.2
  have lp := (rep.payload _ (layout.rows.left _ l).own (layout.left.cell _ l)).2
  have rp := (rep.payload _ (layout.rows.right _ r).own (layout.right.cell _ r)).2
  have leq := lp.symm.trans (congrArg Prod.fst result)
  have req := rp.symm.trans (congrArg Prod.snd result)
  have backL := ready.lookup _ _ (layout.lmem _ l)
  have backR := ready.lookup _ _ (layout.rmem _ r)
  have live := ready.alive _ _ (layout.rmem _ r)
  rw [leq] at backL
  rw [req] at backR live
  obtain ⟨mirror,link,same⟩ := attach_spec (out:=returned P) rep backL backR live
  refine ⟨_,_,_,.write run,?_,result,mirror,link,same⟩
  exact (Nat.add_le_add_right (Nat.add_le_add_left paid 16) 4).trans (proportional _)

theorem ready_after (ready : W.Ready v) (e : ExecutedSearch) :
    W.Ready {v with heap:=commit W.loc v.heap (some e)} :=
  ready.lift (commit_frame ..) (fun _ _ => rfl)

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
