module

public import DCH.Merger.Machine.ReplaceSymbolicBatch

import Mathlib.Tactic

/-! Each search runs with the original source heads and the heap left by its predecessor. Its raw jump links, stable names and payloads remain readable in the presence of the preceding writes. -/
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


theorem perform (rep : Mirrors m v.heap D s) (ok : Good s D) (ready : W.Ready v)
    (all_ : Complete Y W) (sub : Y.points⊆D.image (point s)) (gp : NoThreeCollinear Y.points)
    (admit : Admitted Y W jobs) :
    ∃ k m',Performed Y W s D v m jobs k m' ∧ k≤batchCost jobs := by
  induction jobs generalizing v m with
  | nil => exact ⟨2,m,⟨⟨[],[],.nil,.nil,rfl⟩,rep,rfl,fun _ => rfl⟩,by simp [batchCost]⟩
  | cons o jobs ih =>
    have permitted : Admitted Y W jobs := fun _ h => admit _ (List.mem_cons_of_mem _ h)
    cases o with
    | none =>
      obtain ⟨k,z,⟨⟨ps,out,well,run,answers⟩,mirror,keys,payloads⟩,paid⟩ := ih rep ready permitted
      refine ⟨_,_,⟨⟨none::ps,out,.cons trivial well,.skip run,answers⟩,mirror,keys,payloads⟩,?_⟩
      simp only [batchCost,List.length_cons,List.map_cons,List.sum_cons,gapTime,Option.map_none,
        Option.getD_none,zero_add] at *
      omega
    | some e =>
      obtain ⟨a,issued⟩ := supply all_ (admit (some e) List.mem_cons_self e rfl)
      obtain ⟨val,z,t,one,toll,ends,mirror,_,stored⟩ := call rep ok ready all_ sub gp issued
      let u : BridgeCode.Mem := {v with heap:=commit W.loc v.heap (some e)}
      obtain ⟨k,z',⟨⟨ps,out,well,run,answers⟩,post_,keys,payloads⟩,paid⟩ :=
        ih (v:=u) mirror (ready_after ready e) permitted
      have back (i) : fetch z' i=fetch m i := (payloads i).trans (one.keeps i)
      have result : contacts s z' val=e.finish := by
        unfold contacts at *
        rw [back,back];exact ends
      refine ⟨_,_,⟨⟨some a::ps,val::out,.cons issued well,.search one run,?_⟩,
        post_,keys.trans stored,back⟩,?_⟩
      · rw [List.map_cons,result,answers];rfl
      · simp only [batchCost,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add] at paid ⊢
        have eq : gapTime (some e)=searchCost e.departed.length := rfl
        rw [eq]
        omega

theorem Performed.writes (result : Performed Y W s D v m jobs g m')
    (run : PublicWrites v.heap h W.loc (landings jobs)) (i : ℕ) (f : Word)
    (got : FingerTree.Code.read h i 5=some f) :
    lookup m' i 5=ptr f := by
  obtain ⟨_,lk,_⟩ := FingerTree.Code.fetch got
  have live : i∈v.heap.keys := run.1 ▸ Finmap.mem_of_lookup_eq_some lk
  apply result.mirror.link
  rw [incoming,(edits_public_fields ..).2 i live,←run.2 i live,got]

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
