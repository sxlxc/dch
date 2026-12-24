module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverConsult
import Mathlib.Tactic

/-! Costed four-command kernel over a ten-field store. -/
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
abbrev Core := PointerMachine.Store regs 10

def loadCore (m : Core) : Home :=
  scrub ((⟨fun _ => .nil,m.heap⟩ : PointerMachine.Store 9 10).extend m.reg)

def localCore (home : Home) (region : Rows 10) : Core :=
  ⟨home.extra (R:=9) (K:=regs),region⟩

theorem load_reg (home : Home) (region : Rows 10) :
    (loadCore (localCore home region)).reg=(scrub home).reg := by
  funext i
  unfold loadCore
  rw [cleaned,cleaned]
  split_ifs with h
  · obtain ⟨j,eq⟩ : ∃j : Fin regs,i=Fin.natAdd 9 j := by
      have le := input_index h
      refine ⟨⟨i.val-9,?_⟩,?_⟩
      · have := i.isLt
        simp only [arity,total,depth,regs] at this ⊢
        omega
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [eq];simp [Store.extend,localCore,Store.extra]
  rfl

theorem load_full (home : Home) : loadCore (localCore home home.heap)=scrub home :=
  congrArg (fun g => PointerMachine.Store.mk g home.heap) (load_reg _ _)

def initList : List (Fin slots) :=
  (Finset.univ.filter (fun i => ¬Used i ∧ i≠1 ∧ i≠2)).toList
def wrapped (P : Program) : Program :=
  .seq 0 ((ClearRegisters.code initList).code 0) P
def shift := 2*initList.length+1

def kernel : SingleChart.Program regs 10 where
  edit d₀ := wrapped (edit d₀)
  vertical := wrapped (query (SplitSession.maxRead.bank 24))
  contact := wrapped (query (SplitSession.touchRead.bank 24))

theorem prepared (s : Home) (p : Point) (arg : Argument (K:=regs) s p) :
    ClearRegisters.clean s initList=input (scrub s) p := by
  have eq : (ClearRegisters.clean s initList).reg=(input (scrub s) p).reg := by
    funext i
    change (if i∈initList then Word.nil else s.reg i)=
      Function.update (Function.update (scrub s).reg 1 (.scalar p.1)) 2 (.scalar p.2) i
    by_cases one : i=1
    · subst i;rw [Function.update_of_ne (show (1:Fin slots) ≠ 2 by decide),Function.update_self];simpa [initList] using (show s.reg 1=.scalar p.1 from arg.1)
    by_cases two : i=2
    · subst i;simpa [initList] using (show s.reg 2=.scalar p.2 from arg.2)
    rw [Function.update_of_ne two,Function.update_of_ne one,cleaned]
    by_cases h : Used i <;> simp [initList,h,one,two]
  exact congrArg (fun g => PointerMachine.Store.mk g s.heap) eq

theorem wrapped_runs (P : Program) (arg : Argument (K:=regs) home p)
    (go : P.Runs (input (scrub home) p) dest time peak) :
    (wrapped P).Runs home dest (shift+time) peak := by
  have init := ClearRegisters.runs home initList 0
  rw [prepared home p arg] at init
  exact (Routine.seq_runs _ init go).mono (by unfold shift; omega)
    (max_le go.input_size le_rfl)

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
