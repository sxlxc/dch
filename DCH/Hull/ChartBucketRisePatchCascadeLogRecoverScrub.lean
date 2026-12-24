module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverFrameSplit
import Mathlib.Tactic

/-! Retain chart registers and the three persistent flag roots across calls. -/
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

set_option maxRecDepth 6000

abbrev slots := arity+4
def io (i : Fin total) : Fin slots := Fin.castAdd 8 i
def tabReg (i : Fin 24) := io (mount i)
def liveReg (i : Fin (width+slots_)) :=
  io (Fin.castAdd 24 (ChartIndex.persistent 26 i))
inductive Used : Fin slots → Prop
  | chart (i : Fin (width+slots_)) : Used (liveReg i)
  | root : Used (tabReg 0)
  | count : Used (tabReg 16)
  | power : Used (tabReg 17)
  | spine : Used (Arena.head arity)

def scratchList := (Finset.univ.filter (fun i => ¬Used i)).toList
def scrub (s : Home) := ClearRegisters.clean s scratchList

theorem cleaned (s : Home) (i : Fin slots) :
    (scrub s).reg i=if Used i then s.reg i else .nil := by
  by_cases h : Used i <;> simp [scrub,ClearRegisters.clean,scratchList,h]

theorem kept (s : Home) {i : Fin slots} (h : Used i) :
    (scrub s).reg i=s.reg i := (cleaned s i).trans (ite_eq_left h)

theorem input_index {i : Fin slots} (h : Used i) : 9 ≤ i.val := by
  cases h <;> simp [liveReg,io,ChartIndex.persistent,tabReg,mount,Arena.head,arity,total,depth]

theorem held (s : Home) : Held (core s) (core (scrub s)) :=
  ⟨funext (fun i => kept s (.chart i)),kept s .root,kept s .count,kept s .power⟩

theorem scrub_ext (heap : dest.heap=home.heap)
    (head : dest.reg (Arena.head arity)=home.reg (Arena.head arity))
    (save : Held (core home) (core dest)) : scrub dest=scrub home := by
  have regs : (scrub dest).reg=(scrub home).reg := by
    funext i
    rw [cleaned,cleaned]
    split_ifs with h
    · cases h with
      | chart j => exact congrFun save.chart j
      | root => exact save.table.1
      | count => exact save.table.2
      | power => exact save.table.3
      | spine => exact head
    rfl
  exact congrArg₂ PointerMachine.Store.mk regs heap

theorem Resident.scrubbed (old : Resident home caller past a fee R n) :
    Resident (scrub home) caller past a fee R n := by
  have closed : Sealed caller.keys (logical (scrub home)) := by
    refine ⟨old.ready.closed.valid,?_,old.ready.closed.rows⟩
    intro i j eq
    change (scrub home).reg (Arena.port i)=_ at eq
    rw [cleaned] at eq
    split at eq
    · exact old.ready.closed.ports i j eq
    contradiction
  obtain ⟨xs,managed,part,head⟩ := old.listed.records
  refine ⟨⟨closed.guard,old.listed.read,?_,xs,managed,part,(kept home .spine).trans head⟩,
    old.ready.transfer (held _) closed (fun _ miss _ eq => ⟨eq,miss⟩)⟩
  rw [cleaned,old.listed.nil_];simp

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
