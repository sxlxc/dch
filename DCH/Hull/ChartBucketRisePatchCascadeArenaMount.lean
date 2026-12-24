module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaTransfer
import Mathlib.Tactic

/-! Run the costed edit inside the allocation reserve. The same physical execution supplies the marked archive for the next call. -/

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

theorem Mounted.transfer (old : Mounted foreign x past a fee)
    (regs : (work (logical y)).extra=(work (logical x)).extra)
    (closed : Sealed outside y)
    (keep : ∀i∉foreign,∀r,x.heap.lookup i=some r → y.heap.lookup i=some r ∧ i∉outside) :
    Mounted outside y past a fee := by
  refine ⟨closed,old.ready.transfer (projected_extra regs) ?_ ?_⟩
  · simpa only [logical,Arena.project_keys] using closed.valid
  intro i off r rd
  simp only [logical,Arena.project_lookup] at rd ⊢
  obtain ⟨w,hit,rfl⟩ := Option.map_eq_some_iff.mp rd
  obtain ⟨rd,miss⟩ := keep i off _ hit
  exact ⟨by rw [rd];rfl,miss⟩

theorem Mounted.move (old : Mounted foreign x past a fee)
    (regs : y.reg=x.reg) (sub : outside⊆y.heap.keys)
    (keys : y.heap.keys \ outside=x.heap.keys \ foreign)
    (same : ∀i∈x.heap.keys \ foreign,y.heap.lookup i=x.heap.lookup i) :
    Mounted outside y past a fee := by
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
  refine old.transfer (by exact congrArg (fun f => (work (logical (PointerMachine.Store.mk f x.heap))).extra) regs) closed ?_
  intro i off r rd
  have hit : i∈x.heap.keys\foreign :=
    Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,off⟩
  refine ⟨(same i hit).trans rd,?_⟩
  rw [←keys] at hit
  exact (Finset.mem_sdiff.mp hit).2


open Sentinels.Symbolic.RecordKeys

theorem enter_same (arg : Argument u p) : enter u p=u := by
  change u.reg (port 1)=_ ∧ u.reg (port 2)=_ at arg
  obtain ⟨r,s⟩ := arg
  unfold enter
  rw [←r,←s]
  simp only [Store.put,Function.update_eq_self]

theorem Mounted.edit (old : Mounted foreign x past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (scope : DeferredEdits.Within a past R) (arg : Argument (entryState x) p)
    (go : CascadeStep big n a R (del,p) b T) :
    ∃t fresh price time,
      (Reserve.call (cascadeWrite del)).Runs x t (38*time+9) (x.size+1+time) ∧
      Mounted foreign t fresh b price ∧ DeferredEdits.Within b fresh T ∧
      time+cascadeCredit N M n b price fresh≤
        cascadeCredit N M n a fee past+
          cascadeCost hs N M j n del := by
  obtain ⟨frame,keys,ready⟩ := old.begin_
  obtain ⟨v,fresh,price,time,run,after,safe,paid⟩ :=
    cascade_write_run ready limit compareTime scope go
  rw [enter_same arg] at run
  obtain ⟨t,start,out⟩ := reserved old.closed run
    (show Component foreign v fresh b price from
      ⟨frame,(Finset.subset_insert ..).trans keys,after⟩)
  exact ⟨t,fresh,price,time,start,out,safe,paid⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
