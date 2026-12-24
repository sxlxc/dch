module

public import DCH.Merger.Machine.ReplaceSymbolicInvoke

import Mathlib.Tactic

/-! Every candidate and every raw jump target is in the palette for the current inputs. Targets outside the facing cut can be read safely before the overshoot test. -/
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

def Complete (Y : Inputs) (W : World) :=
  ∀g,(W.xs g).map Cell.point=UpperChain (Y.side g).toFinset

theorem sides (Y : Inputs) (rev : Bool) :
    (Y.side rev).toFinset∪(Y.side (!rev)).toFinset=Y.points := by
  cases rev <;> simp [Inputs.side,Inputs.points,Finset.union_comm]

theorem available_of (sub : Y.points⊆D.image (point s)) (all_ : Complete Y W)
    (live : ∀a∈W.bank rev,a.origin∈W.xs rev ∧ a.dest∈W.xs rev)
    (cell : ∀i,i<chain.length → t.cell i∈W.xs rev)
    (arcs : ∀f,tbl.arcs f=savedArcs (W.bank rev) f) : Available D s tbl := by
  have covered (a : Cell) (ha : a∈W.xs rev) : a.point∈D.image (point s) := by
    have here : a.point∈UpperChain (Y.side rev).toFinset := by
      rw [←all_ rev];exact List.mem_map_of_mem ha
    apply sub
    rw [←sides Y rev]
    exact Finset.mem_union_left _ (upperVertices_subset _ (mem_upperChain.mp here))
  refine ⟨fun i hi => covered _ (cell i hi),?_⟩
  intro i _ f c hit
  rw [arcs] at hit
  obtain ⟨a,ma,_,_,rfl⟩ := rawSound hit
  exact covered _ (live a ma).2

theorem cuts (origin : origin_) : e.U∪e.V⊆Y.points := by
  obtain ⟨p,rfl⟩ := origin.plan
  rw [←sides Y rev]
  apply Finset.union_subset_union
  · intro z hz
    change z∈(BridgeCode.cutL ls_ x).toFinset at hz
    simp only [BridgeCode.cutL,cutVertices,List.mem_toFinset,List.mem_filter] at hz
    exact upperVertices_subset _ (mem_upperChain.mp hz.1)
  · intro z hz
    change z∈(BridgeCode.cutR rs_ y).toFinset at hz
    simp only [BridgeCode.cutR,cutVertices,List.mem_toFinset,List.mem_filter] at hz
    exact upperVertices_subset _ (mem_upperChain.mp hz.1)

structure Supplied (Y : Inputs) (W : World) (e : ExecutedSearch) (a : Args) : Prop where
  pair : ∃l∈W.xs a.rev,∃r∈W.xs (!a.rev),l.addr=a.l ∧ r.addr=a.r ∧
    let U := (Y.side a.rev).toFinset
    let B := (Y.side (!a.rev)).toFinset
    Origin e U B l.point r.point (savedLookups U B l.point r.point (W.bank a.rev) (W.bank (!a.rev)))

theorem supply (all_ : Complete Y W) (ran : Launched Y W.bank e) :
    ∃a,Supplied Y W e a := by
  obtain ⟨rev,x,y,origin,event,_⟩ := ran
  have here : x∈upperVertices (Y.side rev).toFinset ∧ y∈upperVertices (Y.side (!rev)).toFinset := by
    cases event with
    | transverse _ _ _ a b => exact ⟨a.1,b.2.1⟩
    | leftRay _ a _ b => exact ⟨a.1,b⟩
    | rightRay _ b _ a => exact ⟨a,b.2.1⟩
    | gap a b => exact ⟨a,b⟩
  have both := And.intro (mem_upperChain.mpr here.1) (mem_upperChain.mpr here.2)
  rw [←all_ rev,←all_ (!rev)] at both
  obtain ⟨l,ml,rfl⟩ := List.mem_map.mp both.1
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp both.2
  exact ⟨⟨rev,l.addr,r.addr⟩,⟨l,ml,r,mr,rfl,rfl,origin⟩⟩

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
