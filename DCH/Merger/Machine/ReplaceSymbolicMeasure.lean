module

public import DCH.Merger.Machine.ReplaceSymbolicToll

import Mathlib.Tactic

/-! The interpreter is deterministic on a supplied request stream. Every evaluation, regardless of its choice of representatives, satisfies the departure bound. The evaluation relation itself has no price premise. -/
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

open BridgeCode (applyEdits incomingWrites gapTime)
variable {jobs fs rs : List (Option ExecutedSearch)} {gap : Option ExecutedSearch}
  {qs : List Ticket} {now : Ray → Option RayRow} {C : RepairBatch.Context}
  {h₀ h₁ h₂ h₃ : Storage} {post : List Point} {g : ℕ}
  {ps : List (Option Args)} {responses : List (ℕ × ℕ)} {m' : Heap}


theorem batch_price (rep : Mirrors m v.heap D s) (ok : Good s D) (ready : W.Ready v)
    (all_ : Complete Y W) (sub : Y.points⊆D.image (point s)) (gp : NoThreeCollinear Y.points)
    (inputs : List.Forall₂ (Fits Y W) jobs ps) (trace : Batch v.reg m ps m' responses g) :
    g≤batchCost jobs := by
  induction inputs generalizing v m m' responses g with
  | nil =>
    cases trace
    simp [batchCost]
  | @cons o arg jobs ps good _ ih =>
    cases trace with
    | skip tail =>
      cases o with
      | some => contradiction
      | none =>
        have paid := ih rep ready tail
        have zero : gapTime none=0 := rfl
        simp only [batchCost,List.length_cons,List.map_cons,List.sum_cons,zero,zero_add] at paid ⊢
        omega
    | search one tail =>
      cases o with
      | none => contradiction
      | some e =>
        obtain ⟨out,z,k,step,fee,_,mirror,_,_⟩ := call rep ok ready all_ sub gp
          (show Supplied Y W e _ from good)
        obtain ⟨rfl,rfl,rfl⟩ := one.unique step
        have paid := ih (v:={v with heap:=commit W.loc v.heap (some e)}) mirror
          (ready_after ready e) tail
        have next : gapTime (some e)=searchCost e.departed.length := rfl
        simp only [batchCost,List.length_cons,List.map_cons,List.sum_cons,next,Nat.mul_add] at paid ⊢
        omega

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
