module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaHome
import Mathlib.Tactic

/-! Charge every instruction in the two physical wrappers. Normalize the stored credit by the guaranteed lower bound of the primary bank. -/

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

def baseline (hs : Merger.Spec ops rep φ C) (N M j : ℕ) :=
  priceMultiple M*credit (cascadeRate N M) M (startState hs j) 0-
    priceMultiple M*startRate hs (cascadeRate N M) M*(4*j^4)

theorem bound_below (big : 256≤j) (N M n : ℕ) (a : State hs baseHeap j) (fee : ℕ)
    (past : Archived rep j) :
    baseline hs N M j≤cascadeCredit N M n a fee past := by
  unfold baseline
  by_cases le : cascadeCredit N M n a fee past ≤
      priceMultiple M*credit (cascadeRate N M) M (startState hs j) 0
  · have h := cascade_work_bound hs big a N M (n:=n) (fee:=fee) (past:=past)
      (w:=priceMultiple M*credit (cascadeRate N M) M (startState hs j) 0-
        cascadeCredit N M n a fee past) (budget:=0) (by omega)
    omega
  omega

def reserve (N M n : ℕ) (s : Home) (frame : Rows 10) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) :=
  688*(cascadeCredit N M n a fee past-baseline hs N M j)+payment s frame

def price (hs : Merger.Spec ops rep φ C) (N M j n : ℕ) (del : Bool) :=
  688*cascadeCost hs N M j n del+166

def edit (del : Bool) : Program := Arena.program (Reserve.call (cascadeWrite del))

theorem Resident.edit (old : Resident home caller past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (scope : DeferredEdits.Within a past R) (arg : Argument (entryState (logical home)) p)
    (go : CascadeStep big n a R (del,p) b T) :
    ∃t fresh q time,
      (Allocated.edit del).Runs home t (18*(38*time+9)) (home.size+1+time) ∧
      Resident t caller fresh b q ∧ DeferredEdits.Within b fresh T ∧
      18*(38*time+9)+reserve N M n t caller fresh b q≤
        reserve N M n home caller past a fee+price hs N M j n del := by
  obtain ⟨v,fresh,q,time,run,post,safe,paid⟩ := old.ready.edit limit compareTime scope arg go
  rw [logical_size] at run
  obtain ⟨t,execute,eq,spine⟩ := old.listed.edit run
  refine ⟨t,fresh,q,time,execute,⟨spine,eq.symm ▸ post⟩,safe,?_⟩
  have low := bound_below big N M n a fee past
  have high := bound_below big N M n b q fresh
  have size := execute.output_size
  have le := old.listed.card
  unfold reserve price payment
  omega

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
