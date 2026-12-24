module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaKernel
import Mathlib.Tactic

/-! The representation hides the allocation lists, archived block images, and local credit. Any caller may supply a disjoint frame on the next invocation. -/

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

def Model (N M n : ℕ) (a : State hs baseHeap j) (R : Finset Point)
    (cr : ℕ) (m : Core) : Prop :=
  ∃past fee,Resident (loadCore m) ∅ past a fee ∧ DeferredEdits.Within a past R ∧
    cr=reserve N M n (loadCore m) ∅ past a fee

theorem Model.size {m : Core} (ok : Model N M n a R cr m) : 4*m.size≤cr := by
  obtain ⟨_,_,_,_,rfl⟩ := ok
  simp only [reserve,payment,show (loadCore m).size=m.size from rfl,Finmap.keys_empty,
    Finset.card_empty,Nat.sub_zero]
  exact Nat.le_add_left ..

theorem Model.first (hs : Merger.Spec ops rep φ C) (N M n : ℕ) :
    ∃cr,Model N M n (startState hs 256) ∅ cr ⟨fun _ => .nil,∅⟩ := by
  let m : Core := ⟨fun _ => .nil,∅⟩
  have cold : ∀i,(loadCore m).reg i=.nil := by
    intro i
    unfold loadCore;rw [cleaned]
    split
    · refine Fin.addCases (m:=9) (n:=regs) (fun j => ?_) (fun j => ?_) i <;>
        simp [m,Store.extend]
    rfl

  exact ⟨_,_,_,Resident.boot hs cold,DeferredEdits.from_original _,rfl⟩

theorem enter_frame (N M n : ℕ)
    (old : Resident (loadCore (localCore home region)) ∅ past a fee)
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller) :
    Resident (scrub home) caller past a fee ∧
      reserve N M n (scrub home) caller past a fee=
        reserve N M n (loadCore (localCore home region)) ∅ past a fee ∧
      home.size=region.keys.card+caller.keys.card :=
  old.attach N M n (load_reg _ _).symm join dis

theorem leave_frame (N M n : ℕ) (old : Resident home caller past a fee)
    (scope : DeferredEdits.Within a past R) :
    ∃region,home.heap=region ∪ caller ∧ region.Disjoint caller ∧
      Model N M n a R (reserve N M n home caller past a fee) (localCore home region) := by
  obtain ⟨join,dis,post,amt⟩ := old.split N M n
  let m := localHeap home caller
  have same : loadCore (localCore home m.heap)=scrub m := load_full m
  refine ⟨m.heap,join,dis,past,fee,?_,scope,?_⟩
  · rw [same];exact post.scrubbed
  rw [same]
  exact amt.symm

theorem Model.unchanged
    (ok : Model N M n a R cr (localCore home region))
    (same : scrub dest=scrub home) :
    Model N M n a R cr (localCore dest region) := by
  have eq : loadCore (localCore dest region)=loadCore (localCore home region) :=
    congrArg (fun g => PointerMachine.Store.mk g region)
      ((load_reg _ _).trans ((congrArg PointerMachine.Store.reg same).trans (load_reg _ _).symm))
  unfold Model at ok ⊢
  rw [eq]
  exact ok

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
