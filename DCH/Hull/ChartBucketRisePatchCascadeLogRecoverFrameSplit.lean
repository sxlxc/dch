module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverHosted
import Mathlib.Tactic

/-! Split off caller rows before publishing the chart to its next owner. -/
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

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

def localHeap (s : Home) (frame : Rows 10) : Home := ⟨s.reg,mask s.heap frame.keys⟩

theorem Resident.split (ok : Resident home caller past a fee R n) :
    home.heap=(localHeap home caller).heap ∪ caller ∧
    (localHeap home caller).heap.Disjoint caller ∧
    Resident (localHeap home caller) ∅ past a fee R n ∧
    reserve (localHeap home caller) ∅ past a fee R=reserve home caller past a fee R := by
  have keys : (localHeap home caller).heap.keys=home.heap.keys \ caller.keys := mask_keys ..
  have dis : (localHeap home caller).heap.Disjoint caller := by
    intro i h hit
    have mem : i∈(localHeap home caller).heap.keys := h
    rw [keys] at mem
    exact (Finset.mem_sdiff.mp mem).2 hit
  have same (i : ℕ) (hi : i∈home.heap.keys \ caller.keys) :
      (localHeap home caller).heap.lookup i=home.heap.lookup i := by
    simp only [localHeap,mask_lookup,ite_eq_right (Finset.mem_sdiff.mp hi).2]
  refine ⟨?_,dis,ok.move rfl (by intro i hi; exact False.elim ((show i∉(∅ : Rows 10).keys by simp) hi)) (by simp [keys]) same,?_⟩
  · apply Finmap.ext_lookup
    intro i
    by_cases hit : i∈caller
    · rw [Finmap.lookup_union_right (show i∉(localHeap home caller).heap from fun h => dis _ h hit),
        ok.listed.read i hit]
    rw [Finmap.union_comm_of_disjoint dis,Finmap.lookup_union_right hit]
    simp only [localHeap,mask_lookup,ite_eq_right (show i∉caller.keys from hit)]
  simp [reserve,payment,Store.size,keys,Finset.card_sdiff_of_subset ok.listed.subset]

theorem Resident.attach (ok : Resident home ∅ past a fee R n)
    (regs : dest.reg=home.reg) (join : dest.heap=home.heap ∪ caller)
    (dis : home.heap.Disjoint caller) :
    Resident dest caller past a fee R n ∧
    reserve dest caller past a fee R=reserve home ∅ past a fee R ∧
    dest.size=home.size+caller.keys.card := by
  have keys : dest.heap.keys \ caller.keys=home.heap.keys := by
    ext i
    have off : i∈home.heap → i∉caller := dis i
    simp only [Finset.mem_sdiff,Finmap.mem_keys,join,Finmap.mem_union]
    tauto
  have sub : caller.keys⊆dest.heap.keys := by
    rw [join]
    exact fun _ h => Finmap.mem_union.mpr (.inr h)
  have size : dest.size=home.size+caller.keys.card := by
    have eq := congrArg Finset.card keys
    rw [Finset.card_sdiff_of_subset sub] at eq
    exact (Nat.sub_add_cancel (Finset.card_le_card sub)).symm.trans (congrArg (·+_) eq)
  refine ⟨ok.move regs ?_ (by simpa using keys) ?_,?_,size⟩
  · intro i hi
    rw [join,Finmap.lookup_union_right (show i∉home.heap from fun h => dis _ h hi)]
  · intro i hi
    rw [join,Finmap.lookup_union_left (show i∈home.heap from (Finset.mem_sdiff.mp hi).1)]
  simp [reserve,payment,size]

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
