module

public import DCH.Merger.Machine.ReplaceSymbolicFind
public import DCH.Merger.Machine.BridgeBatchReadSet

import Mathlib.Tactic

/-! A tagged-heap pointer write. Updating a non-coordinate slot retains every represented scalar payload, including the case where the recipient is also the payload owner. -/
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


def store (m : Heap) (i : ℕ) (j : Fin 9) (dest : Option ℕ) : Heap :=
  match m.lookup i with
  | none => m
  | some r => m.insert i {r with field := Function.update r.field j dest}

theorem store_keys (m : Heap) (i : ℕ) (j : Fin 9) (dest : Option ℕ) :
    (store m i j dest).keys=m.keys := by
  unfold store
  split
  · rfl
  · rename_i r lk
    ext a
    by_cases eq : a=i
    · subst a
      simp [Finmap.mem_keys,←Finmap.lookup_isSome,lk]
    · simp [Finmap.mem_keys,←Finmap.lookup_isSome,Finmap.lookup_insert_of_ne _ eq]

theorem store_field (live : i∈m.keys) (j : Fin 9) (dest : Option ℕ) (k : ℕ) (g : Fin 9) :
    lookup (store m i j dest) k g=if k=i ∧ g=j then dest else lookup m k g := by
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  by_cases eq : k=i
  · subst k
    by_cases same : g=j <;> simp [lookup,store,lk,same]
  · simp [lookup,store,lk,Finmap.lookup_insert_of_ne _ eq,eq]

theorem store_label (m : Heap) (i : ℕ) (j : Fin 9) (dest : Option ℕ) (k : ℕ) :
    label (store m i j dest) k=label m k := by
  unfold store
  split
  · rfl
  · rename_i r lk
    by_cases eq : k=i
    · subst k; simp [label,lk]
    · simp [label,Finmap.lookup_insert_of_ne _ eq]

theorem Mirrors.overwrite (rep : Mirrors m h D s) (live : i∈h.keys)
    {j : Fin 9} (x : j≠0) (y : j≠1) (w : Word) :
    Mirrors (store m i j (ptr w)) (setField h i j w) D s := by
  have here : i∈m.keys := rep.keys.symm ▸ live
  refine ⟨by rw [store_keys,set_keys,rep.keys],?_,?_⟩
  · intro k g z got
    rw [set_read live] at got
    rw [store_field here]
    split at got <;> rename_i cond
    · rw [ite_eq_left cond,Option.some.inj got]
    · rw [ite_eq_right cond,rep.link _ _ _ got]
  · intro c base inside
    have old : HasPayload h c := by
      apply payload_fields base
      intro k g part
      have unused : g≠j := by
        rcases part with ⟨_,rfl⟩|⟨_,rfl|rfl⟩
        · exact Ne.symm x
        · exact Ne.symm x
        · exact Ne.symm y
      rw [set_read live,ite_eq_right (fun hit => unused hit.2)]
    simp only [fetch,store_label,store_field here,Ne.symm x,and_false,↓reduceIte]
    exact rep.payload _ old inside

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
