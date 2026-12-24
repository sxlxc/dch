module

public import DCH.Merger.Machine.ReplaceSymbolicCall
public import DCH.Merger.Machine.BridgeBatchPublicWrites

import Mathlib.Tactic

/-! Compose the calls in program order on one heap. There is no dispatch to the search loop for a skipped request. Four ticks per request and two terminal ticks cover consumption of the request stream and return of both handles. -/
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


inductive Batch (regs : Reg → Word) :
    Heap → List (Option Args) → Heap → List (ℕ × ℕ) → ℕ → Prop where
  | nil {m : Heap} : Batch regs m [] m [] 2
  | skip {m : Heap} {ps : List (Option Args)} {m' : Heap} {out : List (ℕ × ℕ)} {k : ℕ} (tail : Batch regs m ps m' out k) :
      Batch regs m (none::ps) m' out (4+k)
  | search {m : Heap} {a : Args} {val : ℕ × ℕ} {z : Heap} {t : ℕ} {ps : List (Option Args)} {m' : Heap} {out : List (ℕ × ℕ)} {k : ℕ}
      (one : Invoke m regs a val z t) (tail : Batch regs z ps m' out k) :
      Batch regs m (some a::ps) m' (val::out) (4+t+k)

theorem Batch.unique {regs : Reg → Word} {m'' : Heap} {other : List (ℕ × ℕ)} {k t : ℕ}
    (run : Batch regs m ps m' responses k)
    (also : Batch regs m ps m'' other t) : m'=m'' ∧ responses=other ∧ k=t := by
  induction run generalizing m'' other t with
  | nil => cases also;exact ⟨rfl,rfl,rfl⟩
  | skip _ ih =>
    cases also with
    | skip tail =>
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩
  | search hit _ ih =>
    cases also with
    | search next tail =>
      obtain ⟨rfl,rfl,rfl⟩ := hit.unique next
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

def Admitted (Y : Inputs) (W : World) (jobs : List (Option ExecutedSearch)) :=
  ∀o∈jobs,∀e∈o,Launched Y W.bank e

def Fits (Y : Inputs) (W : World) : Option ExecutedSearch → Option Args → Prop
  | none,none => True
  | some e,some a => Supplied Y W e a
  | _,_ => False

def batchCost (jobs : List (Option ExecutedSearch)) :=
  2+4*jobs.length+factor*(jobs.map gapTime).sum

def incoming (W : World) (h : Storage) (jobs : List (Option ExecutedSearch)) :=
  applyEdits h (incomingWrites W.loc (landings jobs))

structure Performed (Y : Inputs) (W : World) (s : Setting) (D : Finset Payload)
    (v : BridgeCode.Mem) (m : Heap) (jobs : List (Option ExecutedSearch)) (k : ℕ) (m' : Heap) : Prop where
  run : ∃ps out,List.Forall₂ (Fits Y W) jobs ps ∧ Batch v.reg m ps m' out k ∧
    out.map (contacts s m')=landings jobs
  mirror : Mirrors m' (incoming W v.heap jobs) D s
  keys : m'.keys=m.keys
  payloads : ∀i,fetch m' i=fetch m i

theorem attach_keeps (m : Heap) (out : ℕ × ℕ) (i : ℕ) : fetch (attach m out).ret i=fetch m i := by
  let j := (lookup m out.2 2).getD 0
  by_cases here : j∈m.keys
  · change fetch (store m j 5 _) _=_
    simp [fetch,store_label,store_field here]
  · have lk : m.lookup j=none := by
      by_contra ne
      exact here (Finmap.mem_keys.mpr (Finmap.lookup_isSome.mp (Option.isSome_iff_ne_none.mpr ne)))
    change fetch (store m j 5 _) _=_
    rw [store,lk]

theorem Invoke.keeps {regs : Reg → Word} {out : ℕ × ℕ}
    (run : Invoke m regs args out m' g) : ∀i,fetch m' i=fetch m i := by
  cases run
  exact attach_keeps _ _

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
