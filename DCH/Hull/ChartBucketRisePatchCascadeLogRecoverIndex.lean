module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverPorts
import Mathlib.Tactic

/-! Flag suspended keys in the physical ticket tree over a disjoint chart frame. -/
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
variable {u v z : Machine} {status : Point → Status} {w : Word}

def Indexed (u : Machine) (frame : Rows 6) (past : Archived rep j) (a : State hs baseHeap j)
    (fee : ℕ) (status : Point → Status) (n : ℕ) (active : Option Point := none) : Prop :=
  ∃h : Rows 6,h.Disjoint frame ∧ Chart hs j (work u) (h ∪ frame) past a fee ∧
    match active with
    | none => TicketTree.Flags.State h (dict u) status n
    | some p => TicketTree.Flags.Ready h (dict u) status n p

theorem Indexed.forget (old : Indexed u frame past a fee status n (some p)) :
    Indexed u frame past a fee status n := by
  obtain ⟨h,dis,chart,ok⟩ := old
  exact ⟨h,dis,chart,TicketTree.Flags.Ready.state ok⟩

def probe : Code := .seq 0 (send.code 0) (RegisterMap.program TicketTree.Flags.get mount)
def probeTime (j : ℕ) := TicketTree.Flags.budget*(j+1)+4

theorem Indexed.lookup (old : Indexed u frame past a fee status n)
    (arg : Given u p) (limit : n≤2^(j+1)) :
    ∃v i,probe.Runs u v (probeTime j) (u.size+2) ∧ Stable u v ∧
      Indexed v frame past a fee status (n+1) (some p) ∧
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

theorem Indexed.marked (old : Indexed u frame past a fee status n (some p)) (value : Status) :
    ∃v,(mark value).Runs u v 4 u.size ∧ Stable u v ∧
      Indexed v frame past a fee (Function.update status p value) n := by
  obtain ⟨h,dis,chart,ok⟩ := old
  obtain ⟨base,heap,sep,rejoin⟩ := isolate chart dis
  obtain ⟨out,k,run,eq,apart,_,valid⟩ := TicketTree.Flags.set_runs
    (s:=dict u) (f:=status) (n:=n) (p:=p) ok heap sep value
  obtain ⟨v,go,safe,reg⟩ := mounted run
  subst out
  obtain ⟨free,next_⟩ := rejoin (t:=work v) safe.chart eq apart
  exact ⟨v,go,safe,k,free,next_,valid.state⟩

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
