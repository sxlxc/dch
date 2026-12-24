module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverKernel
import Mathlib.Tactic

/-! Account for live and revived keys without exposing the postponed set to clients. -/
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
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

set_option maxRecDepth 6000

def Model (hs : Merger.Spec ops rep φ C) (j count budget : ℕ) (B : Finset Point) (cr : ℕ)
    (m : Core) : Prop :=
  ∃a : State hs baseHeap j,∃past fee R n,
    Resident (loadCore m) ∅ past a fee R n ∧ B=a.data.live ∪ R ∧
    cr=reserve (loadCore m) ∅ past a fee R ∧
    a.data.count+R.card≤count ∧ n+(pendingPoints a past).card≤budget

variable {budget cr : ℕ}

theorem unpack (m : Core) :
    (loadCore m).size=m.size := rfl

theorem pending_start (hs : Merger.Spec ops rep φ C) (j : ℕ) :
    pendingPoints (startState hs j) (original (startState hs j))=∅ :=
  Finset.card_eq_zero.mp ((pending_count (.start _)).trans (outstanding_original _))

theorem Model.first (hs : Merger.Spec ops rep φ C) :
    ∃cr,Model hs 256 0 0 ∅ cr ⟨fun _ => .nil,∅⟩ := by
  let m : Core := ⟨fun _ => .nil,∅⟩
  have cold : ∀i,(loadCore m).reg i=.nil := by
    intro i
    unfold loadCore;rw [cleaned]
    split
    · refine Fin.addCases (m:=9) (n:=regs) (fun j => ?_) (fun j => ?_) i <;>
        simp [m,Store.extend]
    rfl
  refine ⟨_,_,_,_,_,_,Resident.boot hs cold,?_,rfl,?_,?_⟩
  · simp [startState];rfl
  · simp [startState];rfl
  simp [pending_start]

theorem enter_frame (old : Resident (loadCore (localCore home region)) ∅ past a fee R n)
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller) :
    Resident (scrub home) caller past a fee R n ∧
      reserve (scrub home) caller past a fee R=
        reserve (loadCore (localCore home region)) ∅ past a fee R ∧
      home.size=region.keys.card+caller.keys.card :=
  old.attach (load_reg _ _).symm join dis

theorem leave_frame (old : Resident home caller past a fee R n)
    (cnt : a.data.count+R.card≤count)
    (lim : n+(pendingPoints a past).card≤budget) :
    ∃region,home.heap=region ∪ caller ∧ region.Disjoint caller ∧
      Model hs j count budget (a.data.live ∪ R) (reserve home caller past a fee R)
        (localCore home region) := by
  obtain ⟨join,dis,post,amt⟩ := old.split
  let m := localHeap home caller
  have same : loadCore (localCore home m.heap)=scrub m := load_full m
  refine ⟨m.heap,join,dis,a,past,fee,R,n,?_,rfl,?_,cnt,lim⟩
  · rw [same];exact post.scrubbed
  rw [same]
  exact amt.symm

theorem Model.unchanged
    (ok : Model hs j count budget S cr (localCore home region))
    (same : scrub dest=scrub home) :
    Model hs j count budget S cr (localCore dest region) := by
  have eq : loadCore (localCore dest region)=loadCore (localCore home region) :=
    congrArg (fun g => PointerMachine.Store.mk g region)
      ((load_reg _ _).trans ((congrArg PointerMachine.Store.reg same).trans (load_reg _ _).symm))
  unfold Model at ok ⊢
  rw [eq]
  exact ok

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
