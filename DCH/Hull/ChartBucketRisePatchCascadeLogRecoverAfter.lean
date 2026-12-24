module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverGate
public import DCH.Hull.ChartEpochTicketRecoveryAfter
import Mathlib.Tactic

/-! Drain the tombstones released by an erase and account for all repairs. -/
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



def Removed (u : Machine) (T U : Finset Point) (p : Point) :=
  Notice u.heap (cursor u) T U p

def reserve (rates : Clocks) (hs : Merger.Spec ops rep φ C) (j : ℕ) (T R : Finset Point) :=
  (probeTime j+100)*T.card+deposit rates hs j*R.card

open Restoration (card_split postpone visible_cost)

set_option maxHeartbeats 800000 in
theorem finish_runs (rates : Clocks) (big : 256≤j)
    (old : Indexed u frame past a fee (flags T R) n (some p))
    (one : u.reg (scratch 1)=.scalar 1) (rem : Removed u T (pendingPoints a past) p)
    (lim : n+T.card≤2^(j+1)) (room : Within j (a.data.count+R.card))
    (sub : R⊆T) (off : p∉T) (outside : ∀p∈T,p∉a.data.live) :
    ∃v w,∃b : State hs baseHeap j,∃q future U l,
      finishLog.Runs u v w (u.size+w) ∧ Ready v frame future b q U l ∧
      b.data.live ∪ U=a.data.live ∪ R ∧ b.data.count+U.card=a.data.count+R.card ∧
      l+(pendingPoints b future).card≤n+T.card+1 ∧
      w+credit rates b q future U≤rates.funds a fee past+
        reserve rates hs j T R+probeTime j+110 := by
  rcases rem with ⟨tag,more⟩|⟨ps,log_,unique,left,part⟩
  · have test : hidden.target u=some true := by
      unfold cursor at tag
      simp [hidden,Comparison.target,one,tag]
    obtain ⟨v,step_,_,next⟩ := old.marked .stale
    have run := Routine.branch_runs (P:=mark .stale) (Q:=replay) test step_
    rw [postpone _ _ _ (fun h => off (sub h)),←more] at next
    refine ⟨v,5,a,fee,past,R,n,run.peak_by_time,⟨?_,next⟩,rfl,rfl,?_,?_⟩
    · rw [more];exact sub.trans (Finset.subset_insert ..)
    · rw [more,Finset.card_insert_of_notMem off];omega
    unfold credit reserve
    rw [more,Finset.card_insert_of_notMem off,Nat.mul_succ]
    omega
  have split := card_split unique left part
  obtain ⟨v,w,b,q,future,U,go,next,live_,cnt,eq,paid⟩ :=
    replay_runs rates big old.forget (by omega) log_ room sub unique left part outside
  have run := Routine.branch_runs (P:=mark .stale) (Q:=replay) (log_test one log_) go
  refine ⟨v,w+1,b,q,future,U,_,run.peak_by_time,next,live_,cnt,?_,?_⟩
  · rw [eq];omega
  have bound := visible_cost (j:=j) (d:=rates.funds a fee past)
    (y:=deposit rates hs j*R.card) split paid
  unfold reserve
  unfold probeTime Restoration.probeTime at *
  omega

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
