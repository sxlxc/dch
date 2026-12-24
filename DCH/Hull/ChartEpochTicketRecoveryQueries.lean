module

public import DCH.Hull.ChartEpochTicketRecoveryCalls
import Mathlib.Tactic

/-! Both queries return a point or an empty answer through the same
ports used by the original chart. Neither query changes the heap or edit credit. -/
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

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}

theorem Ready.vertical (big : 256≤j) (old : Ready u frame past a cap fee R n) (q : Ratio) :
    ∃v ans,(readMax.bank 24).Runs (enter u (q.num,q.den)) v (readTime j) (u.size+pathTime j) ∧
      v.heap=u.heap ∧ PointReply (bank v) ans ∧ DirectionalAnswer (a.data.live ∪ R) q.value ans ∧
      Ready v frame past a cap fee R n := by
  let y := enter u (q.num,q.den)
  have present := old.entered (q.num,q.den)
  obtain ⟨h,dis,chart,valid⟩ := present.2
  have arg := argument u (q.num,q.den)
  obtain ⟨z,ans,go,heap,regs,reply,ok⟩ :=
    Revived.read_max (u:=bank y) chart present.1 big q ⟨arg.1,arg.2⟩
  refine ⟨_,ans,bank_run (u:=y) go,heap,?_,ok,old.1,present.2.query heap regs⟩
  rw [bank_back];exact reply

theorem Ready.contact (big : 256≤j) (old : Ready u frame past a cap fee R n) (p : Point) :
    ∃v ans,(readContact.bank 24).Runs (enter u p) v (touchTime j) u.size ∧
      v.heap=u.heap ∧ PointReply (bank v) ans ∧ ContactResult (a.data.live ∪ R) p ans ∧
      Ready v frame past a cap fee R n := by
  let y := enter u p
  have present := old.entered p
  obtain ⟨h,dis,chart,valid⟩ := present.2
  have arg := argument u p
  obtain ⟨z,ans,go,heap,regs,reply,ok⟩ :=
    Revived.read_contact (u:=bank y) chart present.1 big p ⟨arg.1,arg.2⟩
  refine ⟨_,ans,bank_run (u:=y) go,heap,?_,ok,old.1,present.2.query heap regs⟩
  rw [bank_back];exact reply

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
