module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaCold
import Mathlib.Tactic

/-! The initial credit is bounded by a constant times the fourth power of the epoch exponent, independently of the caller's heap. -/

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

def seedRate (hs : Merger.Spec ops rep φ C) (N M : ℕ) :=
  688*(16*Rise.moveFactor M+priceMultiple M*startRate hs (cascadeRate N M) M*4)

private theorem seed_arith {f a w z : ℕ} (lim : f≤a*j^4) :
    688*(f+z-(z-w*(4*j^4)))≤688*(a+w*4)*j^4 := by
  rw [Nat.mul_assoc 688,Nat.add_mul,Nat.mul_assoc w]
  omega

theorem seed_bound (hs : Merger.Spec ops rep φ C) (N M n : ℕ)
    (big : 256≤j) (s : Home) :
    reserve N M n s s.heap (original (startState hs j)) (startState hs j) 0≤
      seedRate hs N M*j^4 := by
  have bound := Rise.initial_bound (idx:=(startState hs j).data.idx) M big rfl
  rw [reserve,cascadeCredit_original,weighted,Nat.zero_add,
    show payment s s.heap=0 by simp [payment,Store.size],Nat.add_zero]
  exact seed_arith bound

theorem Represents.begin_ (hs : Merger.Spec ops rep φ C) (N M : ℕ) (big : 256≤j)
    (s : Home) (input : s.reg 1=.scalar j) :
    ∃t credit,initEpoch.Runs s t bootTime s.size ∧ t.heap=s.heap ∧
      Represents hs N M j 0 ∅ ∅ credit (localCore t ∅) ∧
      credit≤seedRate hs N M*j^4 := by
  have old := startup hs s j
  obtain ⟨region,join,dis,ok⟩ :=
    leave_frame N M (j^4) old (DeferredEdits.from_original _)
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
  exact ⟨_,_,initEpoch_runs s input,rfl,⟨_,ok,rfl,rfl⟩,seed_bound hs N M (j^4) big (cold s j)⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
