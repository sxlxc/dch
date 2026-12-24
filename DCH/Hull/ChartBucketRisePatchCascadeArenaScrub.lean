module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaQuery
public import DCH.Hull.ChartEpochTicketReserveScrub
import Mathlib.Tactic

/-! The caller owns the public ports. Keep only the chart registers and the head of the release list between calls. -/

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

abbrev slots := arity+4
abbrev regs := ((width+slots_)+26)+8

def io (i : Fin total) : Fin slots := Arena.port (Arena.port i)
def liveReg (i : Fin (width+slots_)) := io (ChartIndex.persistent 26 i)

inductive Used : Fin slots → Prop
  | chart (i : Fin (width+slots_)) : Used (liveReg i)
  | spine : Used (Arena.head arity)

def scratchList := (Finset.univ.filter (fun i => ¬Used i)).toList
def scrub (s : Home) := ClearRegisters.clean s scratchList

theorem cleaned (s : Home) (i : Fin slots) :
    (scrub s).reg i=if Used i then s.reg i else .nil := by
  by_cases h : Used i <;> simp [scrub,ClearRegisters.clean,scratchList,h]

theorem kept (s : Home) {i : Fin slots} (h : Used i) :
    (scrub s).reg i=s.reg i := (cleaned s i).trans (ite_eq_left h)

theorem input_index {i : Fin slots} (h : Used i) : 9 ≤ i.val := by
  cases h <;> simp [liveReg,io,ChartIndex.persistent,Arena.port,Arena.head,arity,total]
  omega



theorem held (s : Home) : (work (desk (scrub s))).extra=(work (desk s)).extra :=
  funext (fun i => kept s (.chart i))

theorem scrub_ext (heap : dest.heap=home.heap)
    (head : dest.reg (Arena.head arity)=home.reg (Arena.head arity))
    (save : (work (desk dest)).extra=(work (desk home)).extra) : scrub dest=scrub home := by
  have regs : (scrub dest).reg=(scrub home).reg := by
    funext i
    rw [cleaned,cleaned]
    split_ifs with h
    · cases h with
      | chart j => exact congrFun save j
      | spine => exact head
    rfl
  exact congrArg₂ PointerMachine.Store.mk regs heap

theorem Resident.scrubbed (old : Resident home caller past a fee) :
    Resident (scrub home) caller past a fee := by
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

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
