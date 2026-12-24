module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaFrame
public import DCH.Hull.ChartEpochTicketReserveQuery
import Mathlib.Tactic

/-! Read-only calls protect all four physical metadata fields with one temporary marker. The query and both marker operations are included in the running time. -/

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


namespace SplitSession.Allocated.Marker
variable {r : ℕ}
local notation "Total" => r
local notation "Arity" => r+4
local notation "Machine" => PointerMachine.Store r 6
local notation "Account" => Host (r+4) 8
local notation "Code" => Routine r 6
local notation "Program" => Routine (r+4+4) 10
def desk (home : Account) := logical (logical home)
def placed (home : Account) := entryState (logical home)

/-- The barrier depends only on the heap. Reuse the four-field projection proof
for the larger register file. -/
def shell (home : Account) : Restoration.LocalArena.Home := ⟨fun _ => .nil,home.heap⟩
def marker (home : Account) := high home.heap
def waiting (home : Account) := Restoration.LocalArena.waiting (shell home)
def trailer (home : Account) := Restoration.LocalArena.trailer (shell home)
theorem extended (home : Account) :
    RecordFields.heap (trailer home) (placed home).heap=waiting home :=
  Restoration.LocalArena.extended (shell home)
theorem bounded (home : Account) (i : ℕ) (hi : i∈(placed home).heap.keys) :
    i≤marker home := Restoration.LocalArena.bounded (shell home) i hi
theorem placed_size (home : Account) :
    (placed home).size=home.size+1 := Restoration.LocalArena.placed_size (shell home)
theorem forget (home : Account) :
    (waiting home).erase (marker home)=home.heap := Restoration.LocalArena.forget (shell home)
variable {time peak : ℕ}
def pin (count : ℕ) := Arena.prev (count+4)

def mark (home : Account) : Account :=
  ⟨Function.update home.reg (pin r) (.ptr (marker home)),waiting home⟩

def extraRegs (home : Account) := (mark home).extra (R:=Total) (K:=8)
def answered (home : Account) (v : Machine) : Account :=
  (PointerMachine.Store.mk v.reg home.heap).extend (extraRegs home)
def query (P : Code) : Program := .seq (pin r)
  (Arena.blankPtr (R:=Arity) (F:=8) (pin r)) (.seq (pin r)
    ((RecordFields.routine P 4).bank 8) (Arena.freePtr (R:=Arity) (F:=8) (pin r)))

theorem hosted (home : Account) :
    (RecordFields.store (trailer home) (placed home)).extend (extraRegs home)=mark home := by
  have eq : RecordFields.store (trailer home) (placed home)=
      (mark home).base (R:=Total) (K:=8) := by
    simp only [RecordFields.store,extended,mark,Store.base,PointerMachine.Store.mk.injEq,and_true]
    funext i
    exact (Function.update_of_ne
      (show Fin.castAdd 8 i≠(pin r) by
        intro h
        have := congrArg Fin.val h; simp [pin,Arena.prev] at this;omega) ..).symm
  rw [eq,extraRegs,Store.extend_base]

theorem query_runs (home : Account) (P : Code) {t : Machine} {D : Finset ℕ}
    (safe : Sealed D (logical home))
    (go : P.Runs (placed home) t time ((placed home).size+peak))
    (same : t.heap=(placed home).heap) :
    (query P).Runs home (answered home t) (time+4) (home.size+1+peak) := by
  have one : (Arena.blankPtr (R:=Arity) (F:=8) (pin r)).Runs home (mark home) 1 (home.size+1) :=
    Arena.blankPtr_runs (R:=Arity) (F:=8) home _
  have ready := Reserve.Barrier.protected_run (trailer home) P (Reserve.entry_guard safe)
    (Finset.mem_insert_self ..) go (by
      intro i hi
      rw [same] at hi
      have eq : marker home=Reserve.high (logical home).heap := by simp [marker,Reserve.high,logical]
      rw [←eq]
      exact bounded _ _ hi)
  have middle := (RecordFields.routine P 4).bank_runs (extraRegs home) ready
  rw [show entryState (logical home)=placed home from rfl,hosted,placed_size] at middle
  let x := (RecordFields.store (trailer home) t).extend (extraRegs home)
  have flag : x.reg (pin r)=.ptr (marker home) := by
    change x.reg (Fin.natAdd Total (5 : Fin 8))=_
    simp only [x,Store.extend,Fin.addCases_right]
    exact Function.update_self ..
  have heap : x.heap=waiting home := by
    change RecordFields.heap (trailer home) t.heap=_
    rw [same,extended]
  have live : marker home∈x.heap := by rw [heap];exact Finmap.mem_insert.mpr (.inl rfl)
  have end_ := Arena.freePtr_runs (R:=Arity) (F:=8) x (pin r) flag live
  rw [heap,forget] at end_
  have path := Routine.seq_runs (pin r) one (Routine.seq_runs (pin r) middle end_)
  exact path.mono (by omega) (max_le (Nat.le_add_right ..)
    (max_le le_rfl middle.output_size))

theorem answered_reg (home : Account) (v : Machine) (i : Fin Total) :
    (desk (answered home v)).reg i=v.reg i := by
  change (answered home v).reg (Fin.castAdd 8 i)=_
  simp [answered,Store.extend]

theorem answered_head (home : Account) (v : Machine) :
    (answered home v).reg (Arena.head Arity)=home.reg (Arena.head Arity) := by
  change (answered home v).reg (Fin.natAdd Total (4 : Fin 8))=_
  simp only [answered,Store.extend,Fin.addCases_right]
  exact Function.update_of_ne (show Arena.head Arity≠(pin r) by simp [Arena.head,pin,Arena.prev]) ..


end SplitSession.Allocated.Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
