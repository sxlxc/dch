module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverCall
import Mathlib.Tactic

/-! Set the exponent and reset all dictionary, recovery and arena registers. -/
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
open Sentinels.Symbolic.RecordKeys
open Buckets.Renew.JournalAdapter.InPlace.Expanded (loc)

def lane (i : Fin (width+105)) := liveReg (loc 105 i)
def level := lane wires.header.level
def zero (s : Home) : Home := ⟨fun _ => .nil,s.heap⟩
def cold (s : Home) (j : ℕ) := (zero s).put level (.scalar j)

theorem core_lane (s : Home) (i : Fin (width+105)) :
    (narrow (work (core s))).extra i=s.reg (lane i) := by
  have h : (narrow (work (core s))).extra i=(work (core s)).extra (loc 105 i) := by
    change (work (core s)).reg
      (Buckets.Renew.JournalAdapter.InPlace.Expanded.regs 105 (Fin.natAdd 9 i))=_
    simp only [Buckets.Renew.JournalAdapter.InPlace.Expanded.regs,Function.Embedding.coeFn_mk,
      Fin.addCases_right];rfl
  exact h

theorem lane_injective : Function.Injective lane := by
  intro i k eq
  have same := congrArg Fin.val eq
  simp only [lane,liveReg,io,ChartIndex.persistent,Fin.val_natAdd,
    Fin.val_castAdd,Nat.add_right_inj] at same
  exact (loc 105).injective (Fin.ext same)

theorem startup (hs : Merger.Spec ops rep φ C) (s : Home) (j : ℕ) :
    Resident (cold s j) s.heap (original (startState hs j)) (startState hs j) 0 ∅ 0 := by
  have miss (i : Fin 4) : Fin.natAdd arity i≠level := by
    intro eq
    have bad := congrArg Fin.val eq
    simp only [level,lane,liveReg,io,Fin.val_natAdd,Fin.val_castAdd] at bad
    have bound := (ChartIndex.persistent 26 (loc 105 wires.header.level)).isLt
    unfold arity total depth at bad
    omega
  have reset (i : Fin 24) : (core (cold s j)).reg (mount i)=.nil := by
    have off : tabReg i≠level := by
      intro eq
      have bad := congrArg Fin.val eq
      simp only [tabReg,mount,Function.Embedding.coeFn_mk,level,lane,liveReg,io,Fin.val_natAdd,Fin.val_castAdd] at bad
      have bound := (ChartIndex.persistent 26 (loc 105 wires.header.level)).isLt
      unfold depth at bad
      omega
    change (cold s j).reg (tabReg i)=.nil
    simp only [cold,Store.put,Function.update_of_ne off];rfl
  refine Resident.initial hs ⟨.inr ?_,?_⟩ (reset 0) (reset 16) (reset 17) ?_ ?_ ?_
  · rw [core_lane]
    exact Function.update_self ..
  · intro i ne
    rw [core_lane]
    exact Function.update_of_ne (show lane i≠level from fun e => ne (lane_injective e)) ..
  · simp only [cold,Store.put,Arena.head,Function.update_of_ne (miss 0)];rfl
  · simp only [cold,Store.put,Arena.null,Function.update_of_ne (miss 3)];rfl
  intro i k eq
  change (cold s j).reg (Arena.port i)=_ at eq
  simp [cold,Store.put,Function.update_apply,zero] at eq
  split at eq <;> contradiction

def others := (Finset.univ.filter (fun i => i≠level)).toList
def initEpoch : Program :=
  .seq 0 ((Assignment.copy 1 level).routine 10) ((ClearRegisters.code others).code 0)
def bootTime := 2+2*others.length

theorem initEpoch_runs (s : Home) (given : s.reg 1=.scalar j) :
    initEpoch.Runs s (cold s j) bootTime s.size := by
  have one := Assignment.runs (a:=.copy 1 level) (s:=s) (t:=s.put level (s.reg 1)) rfl
  have reset := ClearRegisters.runs (s.put level (s.reg 1)) others 0
  have clear : ClearRegisters.clean (s.put level (s.reg 1)) others=cold s j := by
    have eq : (ClearRegisters.clean (s.put level (s.reg 1)) others).reg=(cold s j).reg := by
      funext i
      by_cases hi : i=level <;> simp [ClearRegisters.clean,others,cold,Store.put,hi,given,zero]
    exact congrArg (fun f => PointerMachine.Store.mk f s.heap) eq
  rw [clear] at reset
  exact (Routine.seq_runs 0 one reset).mono (by unfold bootTime;omega) (max_le le_rfl le_rfl)

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
