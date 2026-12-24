module

public import DCH.Hull.ChartEpochTicketReserveBarrier
import Mathlib.Tactic

/-! Allocate one high marker before the wide query and return it at the end. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift hiding Host logical
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}




namespace LocalArena
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

set_option maxRecDepth 6000

def pin := Arena.prev arity

def mark (home : Home) : Home :=
  ⟨Function.update home.reg pin (.ptr (marker home)),waiting home⟩

def extraRegs (home : Home) := (mark home).extra (R:=total) (K:=8)
def answered (home : Home) (v : Machine) : Home :=
  (PointerMachine.Store.mk v.reg home.heap).extend (extraRegs home)
def query (P : Code) : Program := .seq pin
  (Arena.blankPtr (R:=arity) (F:=8) pin) (.seq pin
    ((RecordFields.routine P 4).bank 8) (Arena.freePtr (R:=arity) (F:=8) pin))

theorem hosted (home : Home) :
    (RecordFields.store (trailer home) (placed home)).extend (extraRegs home)=mark home := by
  have eq : RecordFields.store (trailer home) (placed home)=
      (mark home).base (R:=total) (K:=8) := by
    simp only [RecordFields.store,extended,mark,Store.base,PointerMachine.Store.mk.injEq,and_true]
    funext i
    exact (Function.update_of_ne
      (show Fin.castAdd 8 i≠pin by
        intro h
        have := congrArg Fin.val h; simp [pin,Arena.prev,arity] at this;omega) ..).symm
  rw [eq,extraRegs,Store.extend_base]

theorem forget (home : Home) :
    (waiting home).erase (marker home)=home.heap := by
  apply Finmap.ext_lookup;intro i
  by_cases h : i=marker home
  · subst i
    rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr (show marker home∉home.heap from Reserve.missing le_rfl)]
  rw [waiting,Finmap.lookup_erase_ne h,Finmap.lookup_insert_of_ne _ h]

theorem query_runs (home : Home) (P : Code) {t : Machine} {D : Finset ℕ}
    (safe : Sealed D (logical home))
    (go : P.Runs (placed home) t time ((placed home).size+peak))
    (same : t.heap=(placed home).heap) :
    (query P).Runs home (answered home t) (time+4) (home.size+1+peak) := by
  have one : (Arena.blankPtr (R:=arity) (F:=8) pin).Runs home (mark home) 1 (home.size+1) :=
    Arena.blankPtr_runs (R:=arity) (F:=8) home _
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
  have flag : x.reg pin=.ptr (marker home) := by
    change x.reg (Fin.natAdd total (5 : Fin 8))=_
    simp only [x,Store.extend,Fin.addCases_right]
    exact Function.update_self ..
  have heap : x.heap=waiting home := by
    change RecordFields.heap (trailer home) t.heap=_
    rw [same,extended]
  have live : marker home∈x.heap := by rw [heap];exact Finmap.mem_insert.mpr (.inl rfl)
  have end_ := Arena.freePtr_runs (R:=arity) (F:=8) x pin flag live
  rw [heap,forget] at end_
  have path := Routine.seq_runs pin one (Routine.seq_runs pin middle end_)
  exact path.mono (by omega) (max_le (Nat.le_add_right ..)
    (max_le le_rfl middle.output_size))

theorem answered_reg (home : Home) (v : Machine) (i : Fin total) :
    (core (answered home v)).reg i=v.reg i := by
  change (answered home v).reg (Fin.castAdd 8 i)=_
  simp [answered,Store.extend]

theorem answered_head (home : Home) (v : Machine) :
    (answered home v).reg (Arena.head arity)=home.reg (Arena.head arity) := by
  change (answered home v).reg (Fin.natAdd total (4 : Fin 8))=_
  simp only [answered,Store.extend,Fin.addCases_right]
  exact Function.update_of_ne (show Arena.head arity≠pin by simp [Arena.head,pin,Arena.prev]) ..

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
