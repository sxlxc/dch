module

public import DCH.Hull.ChartEpochTicketReserveFrame
public import DCH.Hull.ChartEpochTicketBarrier
import Mathlib.Tactic

/-! Pack both levels of private links under a temporary query marker. -/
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

open PointerMachine.RecordFields (Extra extend store)
def links (h : Rows 10) : Extra 4 :=
  fun i => extend (Arena.metadata (F:=6) (Arena.project h) i) (Arena.metadata h i)
def marker (home : Home) := Reserve.high home.heap
def placed (home : Home) := Reserve.entryState (logical home)

theorem placed_heap (home : Home) :
    (placed home).heap=(core home).heap.insert (marker home) (fun _ => .nil) := by
  simp [placed,entryState,logical,core,marker,Reserve.high]

theorem bounded (home : Home) (i : ℕ) (hi : i∈(placed home).heap.keys) :
    i≤marker home := by
  rw [placed_heap,Finmap.mem_keys,Finmap.mem_insert] at hi
  refine hi.elim (fun h => h.le) (fun h => ?_)
  have h' : i∈(core home).heap.keys := h
  simp only [core,logical,Arena.project_keys] at h'
  exact (Reserve.lt (h:=home.heap) h').le

theorem restored (home : Home) :
    RecordFields.heap (links home.heap) (core home).heap=home.heap := by
  let h := home.heap
  have composed : RecordFields.heap (links h) (core home).heap=
      RecordFields.heap (Arena.metadata (F:=8) h)
        (RecordFields.heap (Arena.metadata (F:=6) (Arena.project h)) (core home).heap) := by
    apply Finmap.ext_lookup;intro i
    rw [RecordFields.lookup,RecordFields.lookup,RecordFields.lookup]
    cases rd : (core home).heap.lookup i with
    | none => rfl
    | some row =>
      simp only [Option.map_some,Option.some.injEq]
      funext j
      fin_cases j <;> rfl
  rw [composed]
  simp [h,core,logical,Arena.heap_project]

def trailer (home : Home) := RecordFields.cleared (links home.heap) (marker home)

def waiting (home : Home) :=
  home.heap.insert (marker home) (fun _ => Word.nil)

theorem extended (home : Home) :
    RecordFields.heap (trailer home) (placed home).heap=waiting home := by
  rw [placed_heap,trailer,RecordFields.allocate,restored];rfl
  simp only [core,logical,Arena.project_keys]
  exact Reserve.missing le_rfl

theorem placed_size (home : Home) : (placed home).size=home.size+1 := by
  rw [Store.size,placed_heap]
  have eq : ((core home).heap.insert (marker home) (fun _ => Word.nil)).keys=
      Insert.insert (marker home) home.heap.keys := by
    ext i; simp only [Finmap.mem_keys,Finmap.mem_insert,Finset.mem_insert]
    have same : (core home).heap.keys=home.heap.keys := by simp [core,logical]
    exact or_congr Iff.rfl (show i∈(core home).heap.keys ↔ i∈home.heap.keys by rw [same])
  rw [eq,Finset.card_insert_of_notMem (show marker home∉home.heap.keys from Reserve.missing le_rfl)]
  rfl

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
