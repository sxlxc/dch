module

public import DCH.Hull.ChartEpochTicketReserveMounted
import Mathlib.Tactic

/-! Transport the chart across calls with unrelated external heaps. -/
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

theorem Mounted.transfer (old : Mounted foreign x past a cap fee R n)
    (regs : Held (logical x) (logical y))
    (closed : Sealed outside y)
    (keep : ∀i∉foreign,∀r,x.heap.lookup i=some r → y.heap.lookup i=some r ∧ i∉outside) :
    Mounted outside y past a cap fee R n := by
  refine ⟨closed,old.ready.transfer regs ?_ ?_⟩
  · simpa only [logical,Arena.project_keys] using closed.valid
  intro i off r rd
  simp only [logical,Arena.project_lookup] at rd ⊢
  obtain ⟨w,hit,rfl⟩ := Option.map_eq_some_iff.mp rd
  obtain ⟨rd,miss⟩ := keep i off _ hit
  exact ⟨by rw [rd];rfl,miss⟩

theorem Mounted.move (old : Mounted foreign x past a cap fee R n)
    (regs : y.reg=x.reg) (sub : outside⊆y.heap.keys)
    (keys : y.heap.keys \ outside=x.heap.keys \ foreign)
    (same : ∀i∈x.heap.keys \ foreign,y.heap.lookup i=x.heap.lookup i) :
    Mounted outside y past a cap fee R n := by
  have closed : Sealed outside y := by
    refine ⟨sub,?_,?_⟩
    · rw [regs,keys];exact old.closed.ports
    intro i v off rd
    have hit : i∈y.heap.keys\outside :=
      Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,off⟩
    rw [keys] at hit
    rw [same i hit] at rd
    rw [keys]
    exact old.closed.rows (Finset.mem_sdiff.mp hit).2 rd
  refine old.transfer (held_of_reg (by unfold logical;rw [regs])) closed ?_
  intro i off r rd
  have hit : i∈x.heap.keys\foreign :=
    Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,off⟩
  refine ⟨(same i hit).trans rd,?_⟩
  rw [←keys] at hit
  exact (Finset.mem_sdiff.mp hit).2

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
