module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaScrub
import Mathlib.Tactic

/-! Install arguments without changing the caller rows, chart registers, reserve invariant or release list. -/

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

def input (s : Home) (p : Point) :=
  (s.put (io (port 1)) (.scalar p.1)).put (io (port 2)) (.scalar p.2)

theorem pointed (s : Home) (p : Point) :
    Marker.placed (input s p)=enter (Marker.placed s) p := by
  have eq : (Marker.placed (input s p)).reg=(enter (Marker.placed s) p).reg := by
    funext i
    change (input s p).reg (io i)=_
    by_cases h : i=port 2
    · subst i;simp only [input,Store.put,enter,Function.update_self]
    by_cases g : i=port 1
    · subst i
      simp only [input,Store.put,enter,Function.update_of_ne h,Function.update_self,
        Function.update_of_ne (show io (port 1)≠io (port 2) by decide)]
    have sep : ∀k, i≠k → io i≠io k :=
      fun _ ne e => ne (Fin.ext (by simpa only [io,Arena.port,Fin.val_castAdd] using congrArg Fin.val e))
    simp only [input,Store.put,enter,Function.update_of_ne h,Function.update_of_ne g,
      Function.update_of_ne (sep _ h),Function.update_of_ne (sep _ g)]
    rfl
  exact congrArg (fun f => PointerMachine.Store.mk f (Marker.placed s).heap) eq

theorem given (s : Home) (p : Point) : Argument (Marker.placed (input s p)) p := by
  rw [pointed];exact enter_arg ..

theorem Resident.given (old : Resident home caller past a fee) (p : Point) :
    Resident (input home p) caller past a fee := by
  have eq : logical (input home p)=
      ((logical home).put (Arena.port (port 1)) (.scalar p.1)).put (Arena.port (port 2)) (.scalar p.2) := by
    have put (s : Home) (d : Fin arity) (w : Word) :
        logical (s.put (Arena.port d) w)=(logical s).put d w := by
      simp only [logical,Store.put]
      congr 1
      funext i
      by_cases h : i=d
      · subst i;simp
      simp [h,Arena.port]
    rw [input,io,io,put,put]
  have closed : Sealed caller.keys (logical (input home p)) := by
    rw [eq]
    refine (old.ready.closed.put _ (v:=.scalar p.1) ?_).put _ ?_
    all_goals intro i e;contradiction
  have save : (work (desk (input home p))).extra=(work (desk home)).extra := by
    change (work (Marker.placed (input home p))).extra=(work (Marker.placed home)).extra
    rw [pointed]
    exact SplitSession.kept ..
  exact ⟨(old.listed.put _ _ (Protection.scalar_avoids _ _)).put _ _
    (Protection.scalar_avoids _ _),old.ready.transfer save closed (fun _ off _ rd => ⟨rd,off⟩)⟩

theorem scrub_argument (s : Home) (p : Point) : scrub (input s p)=scrub s := by
  have eq : (scrub (input s p)).reg=(scrub s).reg := by
    funext i
    rw [cleaned,cleaned]
    split_ifs with hi
    · have le := input_index hi
      have n1 : i≠io (port 1) := fun e => (by rw [e] at le;exact (by decide : ¬9≤1) le)
      have n2 : i≠io (port 2) := fun e => (by rw [e] at le;exact (by decide : ¬9≤2) le)
      simp only [input,Store.put,Function.update_of_ne n2,Function.update_of_ne n1]
    rfl
  exact congrArg (fun g => PointerMachine.Store.mk g s.heap) eq

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
