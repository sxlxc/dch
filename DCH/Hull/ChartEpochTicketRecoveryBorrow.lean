module

public import DCH.Hull.ChartEpochTicketRecoveryIndex
public import DCH.Hull.ChartSlotArchiveLog
public import DCH.Machine.Until
import Mathlib.Tactic

/-! Move the log into temporary caller-owned rows. Each such row can
be released as soon as its coordinate has been read. -/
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

structure Held (u v : Machine) : Prop where
  chart : (work v).extra=(work u).extra
  table : TicketTree.Flags.Keeps (dict u) (dict v)

theorem Indexed.outside (old : Indexed u frame past a cap fee status n) :
    ∃base : Rows 6,u.heap=frame ∪ base ∧ frame.Disjoint base ∧
      ∀{v : Machine} {k : Rows 6},Held u v → v.heap=k ∪ base → k.Disjoint base →
        Indexed v k past a cap fee status n := by
  obtain ⟨h,dis,chart,valid⟩ := old
  change TicketTree.Flags.State h (dict u) status n at valid
  cases chart with
  | initial cold eq clear =>
    refine ⟨h,eq.trans (Finmap.union_comm_of_disjoint dis),dis.symm,?_⟩
    intro v k save heap sep
    refine ⟨h,sep.symm,.initial ⟨?_,?_⟩ (heap.trans (Finmap.union_comm_of_disjoint sep)) clear,
      valid.transfer save.table⟩ <;> rw [save.chart]
    · exact cold.level
    · exact cold.empty
  | @live a rows c f A eq sep active pair =>
    obtain ⟨x,y⟩ := (Finmap.disjoint_union_right ..).mp sep
    have split : u.heap=frame ∪ (rows ∪ h) := by
      rw [rotated y.symm,Finmap.union_comm_of_disjoint dis.symm];exact eq
    refine ⟨_,split,(Finmap.disjoint_union_right ..).mpr ⟨y.symm,dis.symm⟩,?_⟩
    intro v k save heap free
    obtain ⟨l,r⟩ := (Finmap.disjoint_union_right ..).mp free
    have out : v.heap=rows ∪ (h ∪ k) := by
      rw [heap,rotated l,Finmap.union_comm_of_disjoint r]
    exact ⟨h,r.symm,.live out ((Finmap.disjoint_union_right ..).mpr ⟨x,l.symm⟩)
      (active.same save.chart) pair,valid.transfer save.table⟩

variable {row : Fin 6 → Word}

theorem Indexed.push (old : Indexed u frame past a cap fee status n) (free : i∉u.heap)
    (save : Held u v) (heap : v.heap=u.heap.insert i row) :
    i∉frame ∧ Indexed v (frame.insert i row) past a cap fee status n := by
  obtain ⟨base,eq,dis,rejoin⟩ := old.outside
  rw [eq,Finmap.mem_union,not_or] at free
  refine ⟨free.1,rejoin save (by rw [heap,eq,Finmap.insert_union]) ?_⟩
  intro x hx
  exact (Finmap.mem_insert.mp hx).elim (fun h => h.symm ▸ free.2) (dis _)

theorem Indexed.pop (old : Indexed u (frame.insert i row) past a cap fee status n)
    (free : i∉frame) :
    u.heap.lookup i=some row ∧ ∀{v : Machine},Held u v → v.heap=u.heap.erase i →
      Indexed v frame past a cap fee status n := by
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

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
