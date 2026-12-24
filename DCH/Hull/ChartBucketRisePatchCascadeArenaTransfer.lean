module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaDetach
import Mathlib.Tactic

/-! Move a marked hierarchy to the projected heap after an editor invocation. The reserve marker separates fresh allocations from caller rows. -/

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

theorem Component.transfer (ok : Component foreign u past a fee)
    (regs : (core v).extra=(core u).extra) (ext_ : outside⊆v.heap.keys)
    (keep : ∀i∉foreign,∀r,u.heap.lookup i=some r → v.heap.lookup i=some r ∧ i∉outside) :
    Component outside v past a fee := by
  obtain ⟨frame,guarded,old⟩ := ok
  obtain ⟨rows,heap,dis,restore⟩ := old.isolated
  rw [core_heap] at heap
  have seen (i : ℕ) (hi : i∈rows) : v.heap.lookup i=rows.lookup i ∧ i∉outside := by
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
    have in_ : u.heap.lookup i=some r := by rw [heap,Finmap.lookup_union_left hi,rd]
    obtain ⟨next,no⟩ := keep i (fun hit => dis i hi (guarded hit)) _ in_
    exact ⟨next.trans rd.symm,no⟩
  let after_ := mask v.heap rows.keys
  have keys : after_.keys=v.heap.keys \ rows.keys := mask_keys ..
  refine ⟨after_,?_,restore regs ?_ ?_⟩
  · intro i hi
    rw [keys]
    exact Finset.mem_sdiff.mpr ⟨ext_ hi,fun h => (seen i h).2 hi⟩
  · rw [core_heap]
    apply Finmap.ext_lookup
    intro i
    by_cases hit : i∈rows
    · rw [Finmap.lookup_union_left hit]
      exact (seen i hit).1
    rw [Finmap.lookup_union_right hit,show after_=mask _ _ from rfl,mask_lookup,ite_eq_right (show i∉rows.keys from hit)]
  intro i m h
  change i∈after_.keys at h
  rw [keys] at h
  exact (Finset.mem_sdiff.mp h).2 m


abbrev total := 9+((width+slots_)+26)
abbrev Local := Host total
abbrev Code := Routine total 6
variable {x y : Local}

structure Mounted (foreign : Finset ℕ) (x : Local) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) : Prop where
  closed : Sealed foreign x
  ready : Component foreign (logical x) past a fee

theorem Mounted.begin_ (old : Mounted foreign x past a fee) :
    Component (Insert.insert (high x.heap) foreign) (entryState x) past a fee := by
  refine old.ready.transfer rfl (Reserve.entry_guard old.closed).live ?_
  intro i off r rd
  have mem : i∈x.heap.keys := by
    simpa only [logical,Arena.project_keys] using
      (show i∈(logical x).heap.keys from Finmap.mem_of_lookup_eq_some rd)
  have ne : i≠high x.heap := fun e => Reserve.missing le_rfl (e ▸ mem)
  exact ⟨(Finmap.lookup_insert_of_ne _ ne).trans rd,by simpa [off] using ne⟩

theorem reserved {P : Code} {time peak : ℕ} (old : Sealed foreign x)
    (go : P.Runs (entryState x) u time peak) (out : Component foreign u past a fee) :
    ∃t,(Reserve.call P).Runs x t (38*time+9) (x.size+1+time) ∧
      Mounted foreign t past a fee := by
  obtain ⟨t,b,run,view⟩ := Reserve.call_runs P (Reserve.entry_guard old)
    (Finset.mem_insert_self ..) go
  have local_ := old.runs (Reserve.growing_call P) run
  have eq : (logical t).reg=u.reg := funext view.ports
  refine ⟨t,run,local_,out.transfer ?_ ?_ ?_⟩
  · exact congrArg (fun f => (core (PointerMachine.Store.mk f u.heap)).extra) eq
  · simpa only [logical,Arena.project_keys] using local_.valid
  intro i miss r read
  obtain ⟨v,hit,fields⟩ := view.shape.data i r read
  exact ⟨by simp only [logical,Arena.project_lookup,hit,Option.map_some,fields],miss⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
