module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaSession
import Mathlib.Tactic

/-! An entire epoch from scalar initialization through arbitrary mixed calls and disposal. Every public operation uses the same kernel and the same caller heap. -/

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

namespace SplitSession.Allocated
variable {u v : Desk} {foreign outside : Finset ℕ}
open Buckets.Renew (width)
variable {x y : Local}
open Sentinels.Symbolic.RecordKeys
variable {caller new_ region : Rows 10} {home dest base₀ : Home}
variable {cr : ℕ}
variable {m : Core} {count : ℕ} {S : Finset Point}
open SingleChart (Request)
variable {req : Request} {xs : List Request} {peak : ℕ}

def resume (m : Core) (caller : Rows 10) : Memory regs 10 :=
  ((⟨fun _ => .nil,m.heap ∪ caller⟩ : PointerMachine.Store 9 10)).extend m.reg

theorem release (ok : Represents hs N M j count R S cr m) (dis : m.heap.Disjoint caller) :
    ∃t,discard.Runs (resume m caller) t (cr+2*scratchList.length+2)
      (cr+caller.keys.card) ∧ t.heap=caller ∧ t.reg (Arena.head arity)=.nil := by
  have ready : localCore (resume m caller) m.heap=m := by
    have eq : (resume m caller).extra=m.reg := by
      funext i
      simp [resume,PointerMachine.Store.extra,PointerMachine.Store.extend]
    exact congrArg (fun f => PointerMachine.Store.mk f m.heap) eq
  obtain ⟨t,go,heap,clear⟩ := (show Represents hs N M j count R S cr
    (localCore (resume m caller) m.heap) by rw [ready];exact ok).discard rfl dis
  refine ⟨t,go.mono le_rfl ?_,heap,clear⟩
  change (m.heap ∪ caller).keys.card≤_
  rw [Finmap.keys_union]
  have bound := ok.size
  exact (Finset.card_union_le ..).trans (Nat.add_le_add_right (show m.size≤cr by omega) _)

def capacity (hs : Merger.Spec ops rep φ C) (N M : ℕ) :=
  seedRate hs N M+editRate hs N M+queryRate

private theorem allowance {seed edits cost q : ℕ} (big : 256≤j)
    (small : cost≤2^j) :
    seed*j^4+edits*cost+q*(j+1)≤(seed+edits+q)*2^j := by
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Mixed.quartic big))
    (Nat.mul_le_mul_left _ small)) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)

theorem epoch (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Home) (given : s.reg 1=.scalar j)
    (ok : Input j ∅ ∅ 0 (updates xs)) (budget : bill j (updates xs)≤2^j) :
    let peak := s.size+capacity hs N M*2^j
    ∃t out fee T time z,
      initEpoch.Runs s t bootTime peak ∧ t.heap=s.heap ∧
      Calls j peak s.heap ∅ (localCore t ∅) out time xs ∧ out.heap.Disjoint s.heap ∧
      Represents hs N M j (LowHistory.issued 0 (updates xs)) T
        (LowHistory.result ∅ (updates xs)) fee out ∧
      discard.Runs (resume out s.heap) z (fee+2*scratchList.length+2) peak ∧
      z.heap=s.heap ∧ z.reg (Arena.head arity)=.nil ∧
      time+fee≤seedRate hs N M*j^4+editRate hs N M*bill j (updates xs) := by
  obtain ⟨t,cr,init,heap,old,small⟩ := Represents.begin_ hs N M big s given
  have cap := allowance (seed:=seedRate hs N M) (edits:=editRate hs N M) (q:=queryRate) big budget
  have room : cr+editRate hs N M*bill j (updates xs)+queryRate*(j+1)+s.heap.keys.card≤
      s.size+capacity hs N M*2^j := by
    unfold Store.size capacity
    omega
  obtain ⟨out,fee,T,time,calls,dis,final_,paid⟩ :=
    old.session big limit compareTime (caller:=s.heap)
      (by intro i h;exact (Finmap.notMem_empty h).elim) ok room
  obtain ⟨z,go,done,clear⟩ := release final_ dis
  exact ⟨t,out,fee,T,time,z,init.mono le_rfl (Nat.le_add_right ..),heap,calls,dis,final_,
    go.mono le_rfl (by omega),done,clear,by omega⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
