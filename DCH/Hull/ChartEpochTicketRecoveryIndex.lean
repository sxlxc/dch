module

public import DCH.Hull.ChartEpochTicketRecoveryPorts
import Mathlib.Tactic

/-! The auxiliary dictionary and the chart operate on disjoint parts of
one heap. A search preserves all query roots and leaves the ticket accessible. -/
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

def Indexed (u : Machine) (frame : Rows 6) (past : Archived rep j) (a : State hs baseHeap j)
    (cap fee : ℕ) (status : Point → Status) (n : ℕ) (active : Option Point := none) : Prop :=
  ∃h : Rows 6,h.Disjoint frame ∧ StampedChart hs j (work u) (h ∪ frame) past a cap fee ∧
    match active with
    | none => TicketTree.Flags.State h (dict u) status n
    | some p => TicketTree.Flags.Ready h (dict u) status n p

theorem Indexed.forget (old : Indexed u frame past a cap fee status n (some p)) :
    Indexed u frame past a cap fee status n := by
  obtain ⟨h,dis,chart,ok⟩ := old
  exact ⟨h,dis,chart,TicketTree.Flags.Ready.state ok⟩

def probe : Code := .seq 0 (send.code 0) (RegisterMap.program TicketTree.Flags.get mount)
def probeTime (j : ℕ) := TicketTree.Flags.budget*(j+1)+4

theorem Indexed.lookup (old : Indexed u frame past a cap fee status n)
    (arg : Given u p) (limit : n≤2^(j+1)) :
    ∃v i,probe.Runs u v (probeTime j) (u.size+2) ∧ Stable u v ∧
      Indexed v frame past a cap fee status (n+1) (some p) ∧
      v.reg (mount 18)=.ptr i ∧ v.reg (mount 20)=TicketTree.Flags.encode i (status p) := by
  obtain ⟨h,dis,chart,ok⟩ := old
  change TicketTree.Flags.State h (dict u) status n at ok
  obtain ⟨base,heap,sep,rejoin⟩ := isolate chart dis
  obtain ⟨start,kept,held,x,y⟩ := send_runs u arg
  obtain ⟨out,k,i,run,eq,apart,valid,ptr,word⟩ :=
    TicketTree.Flags.get_runs (p:=p) (ok.transfer held) heap sep x y limit
  obtain ⟨v,go,safe,reg⟩ := mounted run
  subst out
  have all_ := kept.trans safe
  obtain ⟨free,next_⟩ := rejoin (t:=work v) all_.chart eq apart
  refine ⟨v,i,(Routine.seq_runs 0 start go).mono ?_ (max_le (Nat.le_add_right ..) le_rfl),
    all_,⟨k,free,next_,valid⟩,ptr,word⟩
  unfold probeTime;omega

def mark (value : Status) : Code := RegisterMap.program (TicketTree.Flags.set value) mount

theorem Indexed.marked (old : Indexed u frame past a cap fee status n (some p)) (value : Status) :
    ∃v,(mark value).Runs u v 4 u.size ∧ Stable u v ∧
      Indexed v frame past a cap fee (Function.update status p value) n := by
  obtain ⟨h,dis,chart,ok⟩ := old
  obtain ⟨base,heap,sep,rejoin⟩ := isolate chart dis
  obtain ⟨out,k,run,eq,apart,_,valid⟩ := TicketTree.Flags.set_runs
    (s:=dict u) (f:=status) (n:=n) (p:=p) ok heap sep value
  obtain ⟨v,go,safe,reg⟩ := mounted run
  subst out
  obtain ⟨free,next_⟩ := rejoin (t:=work v) safe.chart eq apart
  exact ⟨v,go,safe,k,free,next_,valid.state⟩

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
