module

public import DCH.Merger.Machine.ReplaceSymbolicRequests

import Mathlib.Tactic

/-! Pay for the extra cost of symbolic comparisons from the measured search allowance. Nothing in the conversion depends on the live size, the interpretation, the number of different operands or the deletion history. -/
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


def surcharge := 22+factor

theorem finite_fee (f : Fin 9) (jobs : List (Option ExecutedSearch)) :
    jobs.length+(jobs.map gapTime).sum ≤ (jobs.map (RepairBatch.tick f)).sum := by
  induction jobs with
  | nil => simp
  | cons o jobs ih =>
    have ticket : 1+gapTime o≤RepairBatch.tick f o := by
      cases o <;> simp only [gapTime,RepairBatch.tick,BridgeCode.CrossingRoute.bindingTime,
        Option.map_some,Option.map_none,Option.getD_some,Option.getD_none] <;> omega
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem conversion (f : Fin 9) (rays : rs.length=4) :
    batchCost (fs++rs++[gap]) ≤ surcharge*replacementTime f fs rs gap := by
  have finite := finite_fee f fs
  have fee : (fs.map gapTime).sum+(rs.map gapTime).sum+gapTime gap≤replacementTime f fs rs gap := by
    unfold replacementTime RepairBatch.time;omega
  have count : 2+4*(fs.length+4+1)≤22*replacementTime f fs rs gap := by
    unfold replacementTime RepairBatch.time;omega
  simp only [batchCost,List.length_append,rays,List.length_cons,List.length_nil,List.map_append,
    List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,surcharge,
    Nat.add_mul 22]
  exact Nat.add_le_add count (Nat.mul_le_mul_left factor fee)

structure Costed (Y : Inputs) (C : RepairBatch.Context) (s : Setting) (D : Finset Payload)
    (v : BridgeCode.Mem) (fs rs : List (Option ExecutedSearch)) (gap : Option ExecutedSearch)
    (h₃ : Storage) (m m' : Heap) (k : ℕ) : Prop where
  batch : Performed Y C.toWorld s D v m (fs++rs++[gap]) k m'
  bound : k≤surcharge*replacementTime C.link fs rs gap
  public_ : ∀i f,FingerTree.Code.read h₃ i 5=some f → lookup m' i 5=ptr f

theorem costed (rep : Mirrors m v.heap D s) (ok : Good s D) (sub : Y.points⊆D.image (point s))
    (gp : NoThreeCollinear Y.points) (pre : RepairBatch.Prepared C I Y p v)
    (fin : History C Y v.heap h₁ qs fs) (rays : Results C I Y p now h₁ h₂ allRays rs)
    (last : GapResult C I Y post h₂ h₃ gap) :
    ∃m' k,Costed Y C s D v fs rs gap h₃ m m' k := by
  obtain ⟨k,z,run,paid⟩ := perform rep ok (ready pre) pre.scene.points sub gp
    (admitted fin rays last)
  exact ⟨z,k,run,paid.trans (conversion C.link (rays_admitted rays).2),
    run.writes (actual_public_writes fin rays last)⟩

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
