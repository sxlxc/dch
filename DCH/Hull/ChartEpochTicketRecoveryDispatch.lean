module

public import DCH.Hull.ChartEpochTicketRecoveryInsert
public import DCH.Hull.ChartEpochTicketRecoveryPop
import Mathlib.Tactic

/-! One iteration removes a row from the private stack, looks up its flag,
and retains both the next cursor and a pointer to the flag. -/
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

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

def takeOne : Code := .seq 0 pop probe
def skipOne : Code := mark .absent
def restoreOne : Code := .seq 0 skipOne actual
def action : Code := .branch stale skipOne restoreOne
def body : Code := .seq 0 takeOne action
def drain : Code := .repeatUntil nullTest 0 body

theorem take_runs (old : Indexed u h past a cap fee status n) (lim : n≤2^(j+1))
    (null : zeroed u) (acc : Stack frame h (cursor u) (p::ps)) :
    nullTest.target u=some false ∧
    ∃v k i,takeOne.Runs u v (11+probeTime j) (u.size+(11+probeTime j)) ∧
      Indexed v k past a cap fee status (n+1) (some p) ∧
      zeroed v ∧ Stack frame k (cursor v) ps ∧ Given v p ∧
      v.reg (mount 18)=.ptr i ∧ v.reg (mount 20)=TicketTree.Flags.encode i (status p) := by
  obtain ⟨test,t,k,go,ok,zero,tail,arg⟩ := pop_runs old null acc
  obtain ⟨v,i,run,kept,ready,ptr,word⟩ := ok.lookup arg lim
  refine ⟨test,v,k,i,(Routine.seq_runs 0 go run).peak_by_time,ready,kept.zeroed zero,
    ?_,kept.given arg,ptr,word⟩
  rw [kept.cursor];exact tail

theorem act {peak cost : ℕ} {b : Bool}
    (scan : takeOne.Runs u v (11+probeTime j) (u.size+(11+probeTime j)))
    (test : stale.target v=some b)
    (run : (if b then skipOne else restoreOne).Runs v z cost peak) :
    body.Runs u z (11+probeTime j+1+(cost+1)) (u.size+(11+probeTime j+1+(cost+1))) :=
  (Routine.seq_runs 0 scan
    (Routine.branch_runs (P:=skipOne) (Q:=restoreOne) test run)).peak_by_time

theorem zeroed_actual (null : zeroed u) (t : Work 105) : zeroed (t.extend (carried u)) :=
  (upper t u 2).trans null

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
