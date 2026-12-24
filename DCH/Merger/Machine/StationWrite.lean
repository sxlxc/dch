module

public import DCH.Merger.Machine.StationLine
import Mathlib.Tactic

/-! A two-ended splice in the station list. Station addresses are existing selected rows or equality faces. The old exterior links are read before overwriting the two boundary records. -/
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

structure Stamp where
  addr : ℕ
  seed : StationSeed
  port : EndPort

def previous (book : StationStore) (i : ℕ) := ((book i).map StationNode.prev).getD 0
def following (book : StationStore) (i : ℕ) := ((book i).map StationNode.next).getD 0

def linked (book : StationStore) (i j : ℕ) :=
  following book i=j ∧ previous book j=i

def Stamp.Held (v : Stamp) (book : StationStore) : Prop :=
  ∃x,book v.addr=some x ∧ x.seed=v.seed ∧ x.port=v.port

def enter (book : StationStore) (l : ℕ) : List Stamp → TimeM ℕ StationStore
  | [] => do
    TimeM.tick 1
    pure book
  | a::rest => do
    TimeM.tick 16
    let r := match rest with
      | [] => following book a.addr
      | b::_ => b.addr
    let tail ← enter book a.addr rest
    pure (Function.update tail a.addr (some ⟨a.seed,a.port,l,r⟩))

def write (book : StationStore) (vs : List Stamp) : TimeM ℕ StationStore := do
  TimeM.tick 4
  let l := match vs with
    | [] => 0
    | v::_ => previous book v.addr
  enter book l vs

variable {a b : Stamp} {vs : List Stamp} {l : ℕ}

theorem enter_cost (book : StationStore) (l : ℕ) (vs : List Stamp) :
    (enter book l vs).time=16*vs.length+1 := by
  induction vs generalizing l with
  | nil => simp [enter]
  | cons a vs ih =>
    simp only [enter,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons,ih]
    omega

theorem outside (off : i∉vs.map Stamp.addr) : (enter book l vs).ret i=book i := by
  induction vs generalizing l with
  | nil => rfl
  | cons a vs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    obtain ⟨ne,tail⟩ := off
    simp only [enter,TimeM.ret_bind,TimeM.ret_pure,Function.update_of_ne ne,ih tail]

theorem head (book : StationStore) (l : ℕ) (a : Stamp) (vs : List Stamp) :
    let after_ := (enter book l (a::vs)).ret
    a.Held after_ ∧ previous after_ a.addr=l ∧
    following after_ a.addr=match vs with
      | [] => following book a.addr
      | b::_ => b.addr := by
  simp [Stamp.Held,previous,following,enter,TimeM.ret_bind]

theorem tail_at (nd : ((a::vs).map Stamp.addr).Nodup) (mem : i∈vs.map Stamp.addr) :
    (enter book l (a::vs)).ret i=(enter book a.addr vs).ret i := by
  have ne : i≠a.addr := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ mem)
  simp only [enter,TimeM.ret_bind,TimeM.ret_pure,Function.update_of_ne ne]

theorem enter_held (nd : (vs.map Stamp.addr).Nodup) (mem : a∈vs) :
    a.Held (enter book l vs).ret := by
  induction vs generalizing l with
  | nil => cases mem
  | cons b vs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact (head ..).1
    unfold Stamp.Held
    rw [tail_at nd (List.mem_map_of_mem m)]
    exact ih (List.nodup_cons.mp nd).2 m


theorem chain_frame {is : List ℕ} (ready : is.IsChain (linked book))
    (same : ∀i∈is,out i=book i) : is.IsChain (linked out) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro i j pre rest eq
  have h := List.isChain_iff_forall_rel_of_append_cons_cons.mp ready eq
  unfold linked following previous
  rw [same i (by rw [eq];simp),same j (by rw [eq];simp)]
  exact h

theorem enter_chain (nd : (vs.map Stamp.addr).Nodup) :
    (vs.map Stamp.addr).IsChain (linked (enter book l vs).ret) := by
  induction vs generalizing l with
  | nil => simp
  | cons a vs ih =>
    cases vs with
    | nil => simp
    | cons b vs =>
      refine List.isChain_cons_cons.mpr ⟨⟨(head book l a (b::vs)).2.2,?_⟩,
        chain_frame (ih (l:=a.addr) (List.nodup_cons.mp nd).2) (fun _ m => tail_at nd m)⟩
      unfold previous
      rw [tail_at nd (List.mem_map_of_mem List.mem_cons_self)]
      exact (head book a.addr b vs).2.1

theorem enter_last (nd : (vs.map Stamp.addr).Nodup) (last : (vs.map Stamp.addr).getLast?=some i) :
    following (enter book l vs).ret i=following book i := by
  induction vs generalizing l with
  | nil => cases last
  | cons a vs ih =>
    cases vs with
    | nil =>
      have eq : a.addr=i := Option.some.inj last
      subst i
      exact (head book l a []).2.2
    | cons b vs =>
      have e : ((b::vs).map Stamp.addr).getLast?=some i := by simpa using last
      unfold following
      rw [tail_at nd (List.mem_of_getLast? e)]
      exact ih (List.nodup_cons.mp nd).2 e

structure Written (book out : StationStore) (vs : List Stamp) : Prop where
  rows : ∀v∈vs,v.Held out
  walk : (vs.map Stamp.addr).IsChain (linked out)
  frame : ∀i,i∉vs.map Stamp.addr → out i=book i
  left : ∀i,(vs.map Stamp.addr).head?=some i → previous out i=previous book i
  right : ∀i,(vs.map Stamp.addr).getLast?=some i → following out i=following book i

theorem write_correct (book : StationStore) (nd : (vs.map Stamp.addr).Nodup) :
    let result := write book vs
    Written book result.ret vs ∧ result.time=16*vs.length+5 := by
  simp only [write,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,enter_cost]
  refine ⟨⟨fun _ m => enter_held nd m,enter_chain nd,fun _ miss => outside miss,?_,
    fun _ last => enter_last nd last⟩,by omega⟩
  intro i first
  cases vs with
  | nil => cases first
  | cons a vs =>
    have eq : a.addr=i := Option.some.inj first
    subst i
    exact (head book _ a vs).2.1

end Stations

end DCH.Merger.Physical.PaperReplace
