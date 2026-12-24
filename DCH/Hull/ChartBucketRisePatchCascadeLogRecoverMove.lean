module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverMounted
import Mathlib.Tactic

/-! Move the protected chart state between disjoint caller frames. -/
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
namespace Recover
variable {u v z : Machine} {S : Finset Point} {count : ℕ}

namespace Framed
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

theorem Mounted.transfer (old : Mounted foreign x past a fee R n)
    (regs : Held (logical x) (logical y))
    (closed : Sealed outside y)
    (keep : ∀i∉foreign,∀r,x.heap.lookup i=some r → y.heap.lookup i=some r ∧ i∉outside) :
    Mounted outside y past a fee R n := by
  refine ⟨closed,old.ready.transfer regs ?_ ?_⟩
  · simpa only [logical,Arena.project_keys] using closed.valid
  intro i off r rd
  simp only [logical,Arena.project_lookup] at rd ⊢
  obtain ⟨w,hit,rfl⟩ := Option.map_eq_some_iff.mp rd
  obtain ⟨rd,miss⟩ := keep i off _ hit
  exact ⟨by rw [rd];rfl,miss⟩

theorem Mounted.move (old : Mounted foreign x past a fee R n)
    (regs : y.reg=x.reg) (sub : outside⊆y.heap.keys)
    (keys : y.heap.keys \ outside=x.heap.keys \ foreign)
    (same : ∀i∈x.heap.keys \ foreign,y.heap.lookup i=x.heap.lookup i) :
    Mounted outside y past a fee R n := by
  have closed : Sealed outside y := by
    refine ⟨sub,?_,?_⟩
    · rw [regs,keys];exact old.closed.ports
    intro i v off rd
    have hit : i∈y.heap.keys\outside :=
      Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,off⟩
    rw [keys] at hit
    rw [same i hit] at rd
    rw [keys]
    exact old.closed.rows (Finset.mem_sdiff.mp hit).2 rd
  refine old.transfer (held_of_reg (by unfold logical;rw [regs])) closed ?_
  intro i off r rd
  have hit : i∈x.heap.keys\foreign :=
    Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,off⟩
  refine ⟨(same i hit).trans rd,?_⟩
  rw [←keys] at hit
  exact (Finset.mem_sdiff.mp hit).2

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
