module

public import DCH.Hull.ChartEpochTicketArenaExecute
public import DCH.Hull.ChartEpochTicketArenaReframe
public import DCH.Hull.ChartEpochTicketRecoveryBorrow
import Mathlib.Tactic

/-! Keep the new chart active while physically reclaiming the old one. -/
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

namespace Tracked
open ArenaChart
variable {caller : Rows 8} {source dest : Memory8}



theorem Ready.reclaim {base : Memory8}
    (old : Listed base caller) (new_ : Ready source base.heap past a cap fee R n) :
    ∃t,(ArenaChart.reclaim total).Runs (staged source (base.reg (Arena.head total))) (staged t .nil)
        (payment base caller+8) source.size ∧ Ready t caller past a cap fee R n ∧
      (logical t).reg=(logical source).reg ∧
      ∀rates,potential rates t caller past a fee R=potential rates source base.heap past a fee R := by
  obtain ⟨t,run,spine,out,cost⟩ := old.reclaim new_.1
  refine ⟨t,run,⟨spine,new_.2.1,?_⟩,out.registers,fun _ => congrArg (_+·) cost⟩
  obtain ⟨h,heap,sep,restore⟩ := new_.2.2.outside
  obtain ⟨after,dis⟩ := out.reframe old (heap.trans (Finmap.union_comm_of_disjoint sep)) sep.symm
  have saved : Stable (logical source) (logical t) := fun i => congrFun out.registers _
  have kept : TicketTree.Flags.Keeps (dict (logical source)) (dict (logical t)) :=
    ⟨congrFun out.registers _,congrFun out.registers _,congrFun out.registers _⟩
  exact restore ⟨saved.chart,kept⟩ (after.trans (Finmap.union_comm_of_disjoint dis)) dis.symm

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
