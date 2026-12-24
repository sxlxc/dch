module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverCold
import Mathlib.Tactic

/-! Start with an empty chart, no pending points, and no ticket debt. -/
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
abbrev seedRate (hs : Merger.Spec ops rep φ C) :=
  SplitSession.Allocated.seedRate hs measured.key measured.nav

theorem seed_bound (hs : Merger.Spec ops rep φ C) (big : 256≤j) (s : Home) :
    reserve s s.heap (original (startState hs j)) (startState hs j) 0 ∅≤
      seedRate hs*j^4 := by
  let h : SplitSession.Allocated.Home := ⟨fun _ => .nil,s.heap⟩
  simp only [reserve,credit,pending_start,Finset.card_empty,Nat.mul_zero,
    Nat.add_zero]
  exact SplitSession.Allocated.seed_bound hs measured.key measured.nav (j^4) big h

theorem Model.begin_ (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (s : Home) (input : s.reg 1=.scalar j) :
    ∃t credit,initEpoch.Runs s t bootTime s.size ∧ t.heap=s.heap ∧
      Model hs j 0 0 ∅ credit (localCore t ∅) ∧
      credit≤seedRate hs*j^4 := by
  have old := startup hs s j
  obtain ⟨region,join,dis,ok⟩ :=
    leave_frame old (count:=0) (budget:=0) (by simp [startState];rfl) (by simp [pending_start])
  have none : region=∅ := by
    apply Finmap.ext_lookup
    intro i
    have miss : i∉region := by
      intro hit
      apply dis i hit
      change i∈(cold s j).heap
      rw [join];exact Finmap.mem_union.mpr (.inl hit)
    rw [Finmap.lookup_eq_none.mpr miss,Finmap.lookup_eq_none.mpr Finmap.notMem_empty]
  subst region
  rw [show (startState hs j).data.live ∪ ∅=∅ from Finset.empty_union _] at ok
  exact ⟨_,_,initEpoch_runs s input,rfl,ok,seed_bound hs big (cold s j)⟩

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
