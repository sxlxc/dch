module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverHistory
public import DCH.Hull.ChartBucketRisePatchCascadeArenaEpoch
import Mathlib.Tactic

/-! Isolate both the marked hierarchy and the revival flags from the caller heap. -/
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
theorem Ready.isolated (old : Ready u frame past a fee R n) :
    ∃local_ : Rows 6,u.heap=local_ ∪ frame ∧ local_.Disjoint frame ∧
      ∀{v : Machine} {new_ : Rows 6},Held u v → v.heap=local_ ∪ new_ → local_.Disjoint new_ →
        Ready v new_ past a fee R n := by
  obtain ⟨rows,heap,dis,after⟩ := old.2.outside
  refine ⟨rows,heap.trans (Finmap.union_comm_of_disjoint dis),dis.symm,?_⟩
  intro v new_ held eq sep
  exact ⟨old.1,after held (eq.trans (Finmap.union_comm_of_disjoint sep)) sep.symm⟩


def Component (D : Finset ℕ) (u : Machine) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) (R : Finset Point) (n : ℕ) :=
  ∃frame,D⊆frame.keys ∧ Ready u frame past a fee R n

variable {foreign outside : Finset ℕ}

theorem Component.transfer (ok : Component foreign u past a fee R n)
    (regs : Held u v) (ext_ : outside⊆v.heap.keys)
    (keep : ∀i∉foreign,∀r,u.heap.lookup i=some r → v.heap.lookup i=some r ∧ i∉outside) :
    Component outside v past a fee R n := by
  obtain ⟨frame,guarded,old⟩ := ok
  obtain ⟨rows,heap,dis,restore⟩ := old.isolated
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
  · apply Finmap.ext_lookup
    intro i
    by_cases hit : i∈rows
    · rw [Finmap.lookup_union_left hit]
      exact (seen i hit).1
    rw [Finmap.lookup_union_right hit,show after_=mask _ _ from rfl,mask_lookup,ite_eq_right (show i∉rows.keys from hit)]
  intro i m h
  change i∈after_.keys at h
  rw [keys] at h
  exact (Finset.mem_sdiff.mp h).2 m

theorem held_of_reg (eq : v.reg=u.reg) : Held u v :=
  ⟨Stable.chart (fun _ => congrFun eq _),congrFun eq _,congrFun eq _,congrFun eq _⟩


namespace Tracked
open ArenaChart
abbrev Memory8 := Host total
variable {caller : Rows 8} {source dest : Memory8}
def input (u : Memory8) (p : Point) :=
  (u.put (Arena.port 1) (.scalar p.1)).put (Arena.port 2) (.scalar p.2)

theorem logical_input (u : Memory8) (p : Point) : logical (input u p)=enter (logical u) p := by
  have put (s : Memory8) (d : Fin total) (w : Word) :
      logical (s.put (Arena.port d) w)=(logical s).put d w := by
    simp only [logical,Store.put]
    congr 1
    funext i
    by_cases h : i=d
    · subst i;simp
    simp [h,Arena.port]
  rw [input,put,put];rfl

end Tracked
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
