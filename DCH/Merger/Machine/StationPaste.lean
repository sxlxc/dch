module

public import DCH.Merger.Machine.StationKeys
import Mathlib.Tactic

/-! Join the new block to the old station list by the two shared endpoints. No operation on an exterior station is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {n n' : Names} {pre tail : List SiteKey} {vs : List Stamp}

def Ready (S : Finset Point) (n : Names) (k : SiteKey) (z : Stamp) :=
  z.addr=n.id k ∧ z.port=n.dataFor k ∧ Fits S z.seed k

def Aligned (S : Finset Point) (n : Names) (ks : List SiteKey) (vs : List Stamp) :=
  List.Forall₂ (Ready S n) ks vs

theorem Aligned.addresses (ok : Aligned S n ks vs) :
    vs.map Stamp.addr=ks.map n.id := by
  induction ok with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,h.1,ih]

theorem Aligned.rows (ok : Aligned S n ks vs) (written : ∀v∈vs,v.Held out) :
    ∀k∈ks,Loaded S out n k := by
  induction ok with
  | nil => simp
  | @cons k v ks vs r _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨z,read,seed,port⟩ := written v List.mem_cons_self
      rw [r.1] at read
      exact ⟨z,read,seed ▸ r.2.2,port.trans r.2.1⟩
    exact ih (fun _ h => written _ (List.mem_cons_of_mem _ h)) _ m

theorem Line.relabel (hold : Line S book n ks) (eq : ∀k∈ks,n'.dataFor k=n.dataFor k) :
    Line S book n' ks := by
  have names : ∀k∈ks,n'.id k=n.id k := fun k h => congrArg address (eq k h)
  refine ⟨?_,by rw [List.map_congr_left names];exact hold.walk⟩
  intro k h
  rw [Loaded,names k h,eq k h]
  exact hold.rows k h

theorem splice (first : ks.head?=some x) (last : ks.getLast?=some y)
    (left : Line S book n (pre++[x])) (right : Line S book n (y::tail))
    (nd : ((pre++ks++tail).map n.id).Nodup) (ok : Aligned S n ks vs) :
    let result := write book vs
    Line S result.ret n (pre++ks++tail) ∧ result.time=16*ks.length+5 := by
  rw [List.map_append,List.map_append,←ok.addresses] at nd
  have size : ks.length=vs.length := List.Forall₂.length_eq ok
  obtain ⟨done,paid⟩ := write_correct book (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  refine ⟨⟨?_,?_⟩,by rw [size,paid]⟩
  · intro k m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · rw [Loaded,done.prior nd (List.mem_map_of_mem m)]
        exact left.rows k (List.mem_append_left _ m)
      exact ok.rows done.rows k m
    rw [Loaded,done.post nd (List.mem_map_of_mem m)]
    exact right.rows k (List.mem_cons_of_mem _ m)
  · rw [List.map_append,List.map_append,←ok.addresses]
    refine done.splice (i:=n.id x) (j:=n.id y) nd ?_ ?_ ?_ right.walk
    · simp [ok.addresses,first]
    · simp [ok.addresses,last]
    · simpa only [List.map_append,List.map_cons,List.map_nil] using left.walk

end Stations

end DCH.Merger.Physical.PaperReplace
