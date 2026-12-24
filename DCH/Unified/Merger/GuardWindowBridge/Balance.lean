module

public import DCH.Unified.Merger.GuardWindowBridge.Finish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Wire

def retained (a : Direction.Plan) := a.w.result.1.length+a.w.result.2.length
def consumed (a : Direction.Plan) := a.spent.keys.card+a.w.guards.length

theorem balance {a : Direction.Plan} {t : Direction.State} {h pool f rest}
    (ready : Direction.Ready a h pool f rest) (done : Direction.Done a rest t) :
    t.heap.keys.card+consumed a = h.keys.card+retained a := by
  obtain ⟨_,guards,cuts,g,_,inst,_,_,heap,dis,same,_⟩ := done.result
  obtain ⟨_,_,_,ng,_⟩ := inst.guards
  obtain ⟨_,_,_,nc,_⟩ := inst.shortcuts
  obtain ⟨old,ids,eq,d,keys,nd,len,_⟩ := ready.localTapes.guards
  have sep := (rows_disjoint_union_right.mp inst.sep).2
  rw [heap,rows_union_card dis,rows_union_card sep,rows_union_card inst.apart,
    ready.heap,rows_union_card ready.sep,eq,rows_union_card d,rows_union_card ready.apart,
    keys,List.toFinset_card_of_nodup nd,len,same,ng,nc,consumed,retained]
  omega

def Account (a b : Direction.Plan) (n m : ℕ) :=
  m+consumed a+consumed b = n+retained a+retained b

theorem both {a b : Direction.Plan} {v w : Direction.State} {h pool f rest other g}
    (one : Direction.Ready a h pool f rest) (first : Direction.Done a rest v)
    (two : Direction.Ready b v.heap pool g other) (last : Direction.Done b other w) :
    Account a b h.keys.card w.heap.keys.card := by
  have := balance one first
  have := balance two last
  unfold Account
  omega

theorem same_account {a b : Direction.Plan} {l r : Word} {n m : ℕ}
    (h : Account (Ports.withHead a l) (Ports.withHead b r) n m) : Account a b n m := by
  unfold Account consumed retained Ports.withHead at h
  exact h

theorem combine {a b : Direction.Plan} {i j k m n : ℕ}
    (first : Account a b i j) (last : k+m = j+n) :
    k+m+consumed a+consumed b = i+retained a+retained b+n := by
  unfold Account at first
  omega

end Wire

end DCH.Unified.Merger.GuardWindowBridge
