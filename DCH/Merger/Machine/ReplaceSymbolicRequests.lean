module

public import DCH.Merger.Machine.ReplaceSymbolicPerform

import Mathlib.Tactic

/-! Derive the arguments needed for a batch from the existing finite, ray and separator-gap histories. The program does not receive an ordering oracle or a bound on the number of departures. -/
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


theorem ready (pre : RepairBatch.Prepared C I Y p v) : C.toWorld.Ready v :=
  ⟨pre.scene.sources,pre.scene.headers,pre.scene.saved,pre.scene.back,pre.scene.alive,
    pre.words.2.2.1,pre.words.2.2.2.1,pre.lo,pre.hi,pre.words.2.2.2.2.1,pre.words.2.2.2.2.2⟩

theorem finite_admitted (run : History C Y h₀ h₁ qs fs) : Admitted Y C.toWorld fs := by
  induction run with
  | nil => simp [Admitted]
  | cons _ _ hit _ ih =>
    intro o m e he
    rcases List.mem_cons.mp m with rfl | h
    · exact (hit e he).2.1
    · exact ih o h e he

theorem rays_admitted {is : List Ray}
    (run : Results C I Y p now h₁ h₂ is rs) : Admitted Y C.toWorld rs ∧ rs.length=is.length := by
  induction run with
  | nil => simp [Admitted]
  | @cons h k t i job is jobs result _ ih =>
    refine ⟨?_,congrArg Nat.succ ih.2⟩
    intro o m e he
    rcases List.mem_cons.mp m with rfl | hx
    · cases sel : scheduledRow I Y p i now with
      | none =>
        rw [RayScan.Result,sel] at result
        rw [result.2] at he;contradiction
      | some z =>
        rw [RayScan.Result,sel] at result
        obtain ⟨_,_,_,_,_,_,_,_,hits⟩ := result
        exact (hits e he).2.1
    · exact ih.1 o hx e he

theorem admitted (fin : History C Y h₀ h₁ qs fs) (rays : Results C I Y p now h₁ h₂ allRays rs)
    (last : GapResult C I Y post h₂ h₃ gap) : Admitted Y C.toWorld (fs++rs++[gap]) := by
  intro o m e hit
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with hf|hr
    · exact finite_admitted fin _ hf _ hit
    · exact (rays_admitted rays).1 _ hr _ hit
  · obtain rfl := List.mem_singleton.mp m
    exact (last.1 _ hit).2.1

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
