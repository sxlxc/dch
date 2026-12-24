module

public import DCH.Hull.ChartEpochTicketReserveQuery
public import DCH.Machine.ClearRegisters
import Mathlib.Tactic

/-! Canonicalize public and scratch registers before reuse with any caller. -/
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

abbrev slots := arity+4
def io (i : Fin total) : Fin slots := Fin.castAdd 8 i
def tabReg (i : Fin 24) := io (mount i)
def liveReg (i : Fin (width+105)) :=
  io (Fin.castAdd 24 (ChartIndex.persistent 26 i))
inductive Used : Fin slots → Prop
  | chart (i : Fin (width+105)) : Used (liveReg i)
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

theorem Resident.scrubbed (old : Resident home caller past a cap fee R n) :
    Resident (scrub home) caller past a cap fee R n := by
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

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
