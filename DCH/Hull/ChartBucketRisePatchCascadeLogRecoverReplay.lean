module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverDrain
import Mathlib.Tactic

/-! Copy and consume the actual cleanup log before returning control to the next request. -/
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
open Restoration (revive_one clear_one suspend_one)
variable {u v z : Machine} {status : Point → Status} {w : Word}

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

def replay : Code := .seq 0 snapshot drain

theorem replay_runs (rates : Clocks) (big : 256≤j)
    (old : Indexed u frame past a fee (flags T R) n)
    (lim : n+ps.length≤2^(j+1)) (log_ : Log u.heap (cursor u) ps)
    (room : Within j (a.data.count+R.card)) (sub : R⊆T) (unique : ps.Nodup)
    (removed : ps.toFinset=T \ pendingPoints a past)
    (part : pendingPoints a past=T \ ps.toFinset)
    (outside : ∀p∈T,p∉a.data.live) :
    ∃v w,∃b : State hs baseHeap j,∃q future U,
      replay.Runs u v w (u.size+w) ∧ Ready v frame future b q U (n+ps.length) ∧
      b.data.live ∪ U=a.data.live ∪ R ∧ b.data.count+U.card=a.data.count+R.card ∧
      pendingPoints b future=pendingPoints a past ∧
      w+credit rates b q future U≤credit rates a fee past R+(probeTime j+40)*ps.length+10 := by
  obtain ⟨v,k,copy,ok,zero,stack⟩ := snapshot_runs old log_
  have eq : pendingPoints a past ∪ ps.reverse.toFinset=T := by
    have subset : ps.toFinset⊆T := removed ▸ Finset.sdiff_subset
    rw [part,List.toFinset_reverse,Finset.sdiff_union_of_subset subset]
  have free (p) (mem : p∈ps.reverse) : p∉a.data.live ∧ p∉pendingPoints a past := by
    have inside := List.mem_toFinset.mpr (List.mem_reverse.mp mem)
    rw [removed] at inside
    exact ⟨outside _ (Finset.mem_sdiff.mp inside).1,(Finset.mem_sdiff.mp inside).2⟩
  obtain ⟨z,w,b,q,future,U,run,next,live_,count_,left,paid⟩ := drain_runs rates big
    (u:=v) (h:=k) (past:=past) (a:=a) (fee:=fee) (R:=R) (n:=n)
    (by rw [eq];exact ok) (by simpa using lim) zero stack room (by rw [eq];exact sub)
    (by simpa using unique) free
  rw [List.length_reverse] at next paid
  refine ⟨z,_,b,q,future,U,(Routine.seq_runs 0 copy run).peak_by_time,next,
    live_,count_,left,?_⟩
  rw [Nat.add_mul] at paid
  rw [Nat.add_mul]
  omega

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
