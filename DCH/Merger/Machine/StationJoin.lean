module

public import DCH.Merger.Machine.StationWrite
import Mathlib.Tactic

/-! The only links that cross a replaced station block are the incoming link to the first station and the outgoing link from the last station. -/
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

variable {pre tail : List ℕ} {vs : List Stamp}

theorem Written.prior (done : Written book out vs)
    (nd : (pre++vs.map Stamp.addr++tail).Nodup) {x} (m : x∈pre) : out x=book x := by
  apply done.frame
  exact fun h => (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 x m x h rfl

theorem Written.post (done : Written book out vs)
    (nd : (pre++vs.map Stamp.addr++tail).Nodup) {x} (m : x∈tail) : out x=book x := by
  apply done.frame
  exact fun h => (List.nodup_append.mp nd).2.2 x (List.mem_append_right _ h) x m rfl

theorem Written.splice (done : Written book out vs)
    (nd : (pre++vs.map Stamp.addr++tail).Nodup)
    (first : (vs.map Stamp.addr).head?=some i) (last : (vs.map Stamp.addr).getLast?=some j)
    (left : (pre++[i]).IsChain (linked book)) (right : (j::tail).IsChain (linked book)) :
    (pre++vs.map Stamp.addr++tail).IsChain (linked out) := by
  have front := chain_frame left.left_of_append (fun _ m => done.prior nd m)
  have back := chain_frame right.tail (fun _ m => done.post nd m)
  refine (front.append done.walk ?_).append back ?_
  · intro x hx y hy
    have eq : y=i := Option.some.inj (by exact (show _=some y from hy).symm.trans first)
    subst y
    have edge := (List.isChain_append.mp left).2.2 x hx i rfl
    rw [linked,done.left i first,following,done.prior nd (List.mem_of_getLast? hx)]
    exact edge
  · intro x hx y hy
    have eq : x=j := by
      change _=some x at hx
      simpa [List.getLast?_append,last] using hx.symm
    subst x
    have edge := right.rel_head? hy
    rw [linked,done.right j last,previous,done.post nd (List.mem_of_mem_head? hy)]
    exact edge

end Stations

end DCH.Merger.Physical.PaperReplace
