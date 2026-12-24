module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverMove
import Mathlib.Tactic

/-! Track the chart and ticket dictionary on a single release list. -/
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

abbrev arity := total+4
abbrev Home := Host arity 8
abbrev Program := Routine (arity+4) 10
variable {caller new_ region : Rows 10} {home dest base₀ : Home}

structure Resident (home : Home) (caller : Rows 10) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) (R : Finset Point) (n : ℕ) : Prop where
  listed : Listed home caller
  ready : Mounted caller.keys (logical home) past a fee R n

def core (home : Home) := logical (logical home)

theorem Resident.initial (hs : Merger.Spec ops rep φ C)
    (cold : Cold (narrow (work (core home))) j)
    (root_ : (core home).reg (mount 0)=.nil)
    (count : (core home).reg (mount 16)=.nil)
    (power : (core home).reg (mount 17)=.nil)
    (head : home.reg (Arena.head arity)=.nil) (clear : home.reg (Arena.null arity)=.nil)
    (plain : Reserve.Within ∅ (logical home).reg) :
    Resident home home.heap (original (startState hs j)) (startState hs j) 0 ∅ 0 := by
  have closed : Sealed home.heap.keys (logical home) := by
    refine ⟨by simp [logical],by simpa [logical] using plain,?_⟩
    intro i r off rd
    have hit : i∈(logical home).heap.keys := Finmap.mem_of_lookup_eq_some rd
    simp [logical,off] at hit
  refine ⟨Listed.initial _ head clear closed.guard.registers,closed,
    (core home).heap,by simp [core,logical],Recover.Ready.initial hs cold root_ count power⟩

theorem Resident.boot (hs : Merger.Spec ops rep φ C) (cold : ∀i,home.reg i=.nil) :
    Resident home home.heap (original (startState hs 256)) (startState hs 256) 0 ∅ 0 := by
  refine Resident.initial hs (Cold.start (fun i => cold _)) (cold _) (cold _) (cold _)
    (cold _) (cold _) ?_
  intro i k eq
  rw [show (logical home).reg i=.nil from cold _] at eq
  contradiction

theorem Resident.move (old : Resident home caller past a fee R n)
    (regs : dest.reg=home.reg)
    (seen : ∀i∈new_,dest.heap.lookup i=new_.lookup i)
    (keys : dest.heap.keys \ new_.keys=home.heap.keys \ caller.keys)
    (same : ∀i∈home.heap.keys \ caller.keys,dest.heap.lookup i=home.heap.lookup i) :
    Resident dest new_ past a fee R n := by
  have live : new_.keys⊆dest.heap.keys := by
    intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    exact Finmap.mem_of_lookup_eq_some ((seen _ hi).trans rd)
  have next := old.ready.move (y:=logical dest) (outside:=new_.keys)
    (by unfold logical;rw [regs]) (by simpa [logical] using live)
    (by simpa [logical] using keys) (by
      intro i hi
      simp only [logical,Arena.project_keys,Arena.project_lookup] at hi ⊢
      rw [same _ hi])
  obtain ⟨xs,managed,part,first⟩ := old.listed.records
  refine ⟨⟨next.closed.guard,seen,by rw [regs,old.listed.nil_],xs,copied managed ?_,
    part.trans keys.symm,by rw [regs,first]⟩,next⟩
  intro i hi
  exact same i (part ▸ List.mem_toFinset.mpr hi)

theorem Resident.reclaim (old : Listed base₀ caller)
    (fresh_ : Resident home base₀.heap past a fee R n) :
    ∃t,(ArenaChart.reclaim arity 8).Runs (staged home (base₀.reg (Arena.head arity)))
      (staged t .nil) (payment base₀ caller+8) home.size ∧
      Resident t caller past a fee R n ∧
      payment t caller=payment home base₀.heap := by
  obtain ⟨t,run,post,out,paid⟩ := old.reclaim fresh_.listed
  refine ⟨t,run,⟨post,fresh_.ready.move out.registers
    (by simpa [logical] using post.subset) ?_ ?_⟩,paid⟩
  · simp only [logical,Arena.project_keys]
    ext i
    by_cases hit : i∈base₀.heap.keys
    · have htt : i∈t.heap.keys ↔ i∈caller.keys := by
        simp only [Finmap.mem_keys,Finmap.mem_iff,out.inside _ hit]
      simp [htt,hit]
    have htt : i∈t.heap.keys ↔ i∈home.heap.keys := by
      simp only [Finmap.mem_keys,Finmap.mem_iff,out.outside _ hit]
    have off : i∉caller.keys := fun h => hit (old.subset h)
    simp [htt,off,hit]
  intro i hi
  simp only [logical,Arena.project_keys,Arena.project_lookup] at hi ⊢
  rw [out.outside _ (Finset.mem_sdiff.mp hi).2]

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
