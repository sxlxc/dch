module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverIndex
import Mathlib.Tactic

/-! Isolate both the table and the marked hierarchy while the replay stack grows and shrinks. -/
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
open Slot.Primary.Lift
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


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

open Merger.Physical.BridgeCode (Atom)

open Merger.Physical.BridgeCode (Script assign load)
open Parametric.Outer Kinetic.Tournament
open TicketTree.Flags (Status flags)
open Grove (original Postponed tombstones)
open JournalAdapter.InPlace.Expanded (W)
namespace Recover
variable {R T : Finset Point} {ps : List Point}
set_option maxRecDepth 6000
open Restoration (rotated)
variable {u v z : Machine} {status : Point → Status} {w : Word}

structure Held (u v : Machine) : Prop where
  chart : (work v).extra=(work u).extra
  table : TicketTree.Flags.Keeps (dict u) (dict v)

theorem Indexed.outside (old : Indexed u frame past a fee status n) :
    ∃base : Rows 6,u.heap=frame ∪ base ∧ frame.Disjoint base ∧
      ∀{v : Machine} {k : Rows 6},Held u v → v.heap=k ∪ base → k.Disjoint base →
        Indexed v k past a fee status n := by
  obtain ⟨h,dis,chart,valid⟩ := old
  change TicketTree.Flags.State h (dict u) status n at valid

  obtain ⟨rows,eq,sep,restore⟩ := chart.isolated
  change u.heap=rows ∪ (h ∪ frame) at eq
  obtain ⟨x,y⟩ := (Finmap.disjoint_union_right ..).mp sep
  have split : u.heap=frame ∪ (rows ∪ h) := by
    rw [rotated y.symm,Finmap.union_comm_of_disjoint dis.symm];exact eq
  refine ⟨_,split,(Finmap.disjoint_union_right ..).mpr ⟨y.symm,dis.symm⟩,?_⟩
  intro v k save heap free
  obtain ⟨l,r⟩ := (Finmap.disjoint_union_right ..).mp free
  have out : v.heap=rows ∪ (h ∪ k) := by
    rw [heap,rotated l,Finmap.union_comm_of_disjoint r]
  exact ⟨h,r.symm,restore (t:=narrow (work v)) (projected_extra save.chart) out
    ((Finmap.disjoint_union_right ..).mpr ⟨x,l.symm⟩),valid.transfer save.table⟩
variable {row : Fin 6 → Word}

theorem Indexed.push (old : Indexed u frame past a fee status n) (free : i∉u.heap)
    (save : Held u v) (heap : v.heap=u.heap.insert i row) :
    i∉frame ∧ Indexed v (frame.insert i row) past a fee status n := by
  obtain ⟨base,eq,dis,rejoin⟩ := old.outside
  rw [eq,Finmap.mem_union,not_or] at free
  refine ⟨free.1,rejoin save (by rw [heap,eq,Finmap.insert_union]) ?_⟩
  intro x hx
  exact (Finmap.mem_insert.mp hx).elim (fun h => h.symm ▸ free.2) (dis _)

theorem Indexed.pop (old : Indexed u (frame.insert i row) past a fee status n)
    (free : i∉frame) :
    u.heap.lookup i=some row ∧ ∀{v : Machine},Held u v → v.heap=u.heap.erase i →
      Indexed v frame past a fee status n := by
  obtain ⟨base,eq,sep,rejoin⟩ := old.outside
  rw [←Finmap.insert_union] at eq
  have dis : frame.Disjoint base := fun j hj => sep _ (Finmap.mem_insert.mpr (.inr hj))
  have away : i∉frame ∪ base := fun h => (Finmap.mem_union.mp h).elim free
    (sep _ (Finmap.mem_insert.mpr (.inl rfl)))
  refine ⟨by rw [eq,Finmap.lookup_insert],?_⟩
  intro v save heap
  apply rejoin save _ dis
  rw [heap,eq]
  apply Finmap.ext_lookup
  intro x
  by_cases same : x=i
  · subst x;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr away]
  rw [Finmap.lookup_erase_ne same,Finmap.lookup_insert_of_ne _ same]

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
