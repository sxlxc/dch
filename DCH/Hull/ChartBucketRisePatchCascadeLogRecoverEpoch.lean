module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverSession
import Mathlib.Tactic

/-! Initialization, mixed chart calls, and full arena reclamation under a single capacity bound. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical
open Buckets (Config Fleet)
open Buckets.Renew.JournalAdapter (Work)
open Slot.Primary.Grove (Archived original)
open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
local notation "slots_" => Buckets.Renew.JournalAdapter.InPlace.Expanded.W 105
variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j N M n fee : ℕ}
  {a b : State hs baseHeap j} {past : Archived rep j} {R T : Finset Point}
  {frame : Rows 6} {big : 256≤j} {p : Point} {del : Bool}
set_option maxRecDepth 6000
open Buckets.Renew (width)
local notation "narrow" => Buckets.Renew.JournalAdapter.InPlace.Expanded.project
open SplitSession.Allocated.Marker (placed answered answered_reg answered_head query query_runs)
namespace Recover
variable {u v z : Machine} {S : Finset Point} {count time peak : ℕ}

namespace Framed
variable {m : Core} {budget cr : ℕ} {caller : Rows 10}
open SingleChart (Request)
variable {req : Request} {xs : List Request}

def resume (m : Core) (caller : Rows 10) : Memory regs 10 :=
  ((⟨fun _ => .nil,m.heap ∪ caller⟩ : PointerMachine.Store 9 10)).extend m.reg

theorem release (ok : Model hs j count budget S cr m) (dis : m.heap.Disjoint caller) :
    ∃t,discard.Runs (resume m caller) t (cr+2*scratchList.length+2)
      (cr+caller.keys.card) ∧ t.heap=caller ∧ t.reg (Arena.head arity)=.nil := by
  have ready : localCore (resume m caller) m.heap=m := by
    have eq : (resume m caller).extra=m.reg := by
      funext i
      simp [resume,PointerMachine.Store.extra,PointerMachine.Store.extend]
    exact congrArg (fun f => PointerMachine.Store.mk f m.heap) eq
  obtain ⟨t,go,heap,clear⟩ := (show Model hs j count budget S cr
    (localCore (resume m caller) m.heap) by rw [ready];exact ok).discard rfl dis
  refine ⟨t,go.mono le_rfl ?_,heap,clear⟩
  change (m.heap ∪ caller).keys.card≤_
  rw [Finmap.keys_union]
  have bound := ok.size
  exact (Finset.card_union_le ..).trans (Nat.add_le_add_right (show m.size≤cr by omega) _)

def capacity (hs : Merger.Spec ops rep φ C) :=
  seedRate hs+editRate hs+queryRate

private theorem allowance {seed edits cost q : ℕ} (big : 256≤j)
    (small : cost≤2^j) :
    seed*j^4+edits*cost+q*(j+1)≤(seed+edits+q)*2^j := by
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Mixed.quartic big))
    (Nat.mul_le_mul_left _ small)) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)

theorem length_le (j : ℕ) (xs : List LowHistory.Request) : xs.length≤Mutable.bill j xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have pos : 1≤quota j x.1 := by unfold quota;split <;> omega
    simp only [List.length_cons,Mutable.bill,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem has_room (budget : Mutable.bill j (updates xs)≤2^j) : Room j 0 0 xs := by
  have lim := (length_le _ _).trans budget
  rw [Room,pow_succ]
  omega

theorem epoch (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (s : Home) (given : s.reg 1=.scalar j)
    (ok : Legal j ∅ 0 (updates xs)) (budget : Mutable.bill j (updates xs)≤2^j) :
    let peak := s.size+capacity hs*2^j
    ∃t out fee time z,
      initEpoch.Runs s t bootTime peak ∧ t.heap=s.heap ∧
      Calls j peak s.heap ∅ (localCore t ∅) out time xs ∧ out.heap.Disjoint s.heap ∧
      Model hs j (LowHistory.issued 0 (updates xs)) (0+2*(updates xs).length)
        (LowHistory.result ∅ (updates xs)) fee out ∧
      discard.Runs (resume out s.heap) z (fee+2*scratchList.length+2) peak ∧
      z.heap=s.heap ∧ z.reg (Arena.head arity)=.nil ∧
      time+fee≤seedRate hs*j^4+editRate hs*Mutable.bill j (updates xs) := by
  obtain ⟨t,cr,init,heap,old,small⟩ := Model.begin_ hs big s given
  have cap := allowance (seed:=seedRate hs) (edits:=editRate hs) (q:=queryRate) big budget
  have room : cr+editRate hs*Mutable.bill j (updates xs)+queryRate*(j+1)+s.heap.keys.card≤
      s.size+capacity hs*2^j := by
    unfold Store.size capacity
    omega
  obtain ⟨out,fee,time,calls,dis,final_,paid⟩ :=
    old.session big (caller:=s.heap)
      (by intro i h;exact (Finmap.notMem_empty h).elim) ok (has_room budget) room
  obtain ⟨z,go,done,clear⟩ := release final_ dis
  exact ⟨t,out,fee,time,z,init.mono le_rfl (Nat.le_add_right ..),heap,calls,dis,final_,
    go.mono le_rfl (by omega),done,clear,by omega⟩

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
