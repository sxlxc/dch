module

public import DCH.Unified.Merger.SiteWorklist.Enqueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Packet
open Splitter (OpenTreeRep)
open FingerTree24Mut (K_del)

def augment (left : Bool) := if left then Splitter.Full.prependCode else Splitter.buildLoop
def extend (left : Bool) := enqueue (augment left) false
def splice (left : Bool) (xs mid : List Item) := if left then mid ++ xs else xs ++ mid

variable {a f g base : Rows 10} {xs mid : List Item} {p : ℕ} {left : Bool}

theorem augment_runs {s : Splitter.Mem}
    (tree : OpenTreeRep s xs p a g) (pkt : Splitter.Packet f mid g)
    (ptr : s.reg 31 = firstPtr mid)
    (sorted : ((splice left xs mid).map Item.key).Pairwise (· < ·)) :
    ∃ t us q h k, (augment left).Runs s t k (f.keys.card+2*(xs.length+mid.length)+1) ∧
      OpenTreeRep t us q h f ∧ values us = values (splice left xs mid) ∧
      k+physSplitter.scale*q ≤ physSplitter.scale*p+Splitter.Full.packetFee*mid.length+K_del+6 := by
  cases left
  · obtain ⟨t,us,q,h,k,go,r,eq,fee⟩ := Splitter.buildLoop_runs tree pkt ptr sorted
    rw [Nat.add_assoc] at fee
    have le := Splitter.Full.scaled fee
    rw [Nat.mul_add K_del,← Nat.mul_assoc,Nat.mul_one] at le
    refine ⟨t,us,q,h,k,go,r,eq,?_⟩
    change k+Splitter.Full.scale*q ≤ Splitter.Full.scale*p+Splitter.Full.packetFee*mid.length+K_del+6
    rw [Splitter.Full.packetFee,Nat.add_mul]
    omega
  exact Splitter.Full.prepend_runs tree pkt ptr sorted

/-- Both one-sided extensions consume the entire incoming chain with
takeCell and leave an open site at the head of the worklist. -/
theorem extend_runs {s : State} {x : SiteRow} {todo : List Site}
    (ctx : Context s x) (tail : WorklistRep base x.nextSite todo f)
    (tree : OpenTreeRep (low s) xs p a g) (pkt : Splitter.Packet f mid g)
    (ptr : s.reg 31 = firstPtr mid)
    (sorted : ((splice left xs mid).map Item.key).Pairwise (· < ·)) :
    ∃ t u q work,
      (extend left).Runs s t work (f.keys.card+2*(xs.length+mid.length)+1+1) ∧
      WorklistRep base (t.reg 32)
        (built x u (values (splice left xs mid)) (physSplitter.scale*q) false::todo) t.heap ∧
      t.reg 34 = s.reg 34 ∧ work+physSplitter.scale*q ≤
        physSplitter.scale*p+Splitter.Full.packetFee*mid.length+K_del+32 := by
  obtain ⟨u,us,q,h,k,go,tr,eq,paid⟩ := augment_runs tree pkt ptr sorted
  have own : (built x u (values (splice left xs mid)) (physSplitter.scale*q) false).Owns h := by
    rw [←eq];exact ⟨q,endpoints tr,rfl⟩
  obtain ⟨t,run,rep,keep⟩ := enqueue_runs ctx tail go tr.heap tr.disj own
  exact ⟨t,u,q,_,run,rep,keep,by omega⟩

end Packet

end DCH.Unified.Merger.SiteWorklist
