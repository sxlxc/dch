module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverCredit
import Mathlib.Tactic

/-! A stale key is revived by changing its dictionary flag. Any genuinely new key runs the arbitrary-height insertion. -/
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

def stale : Comparison total := .equal (mount 20) (mount 18)
def add : Code := .seq 0 probe (.branch stale (mark .revived) actual)

theorem choose {cost peak : ℕ} {hit : Bool}
    (scan : probe.Runs u v (probeTime j) (u.size+2))
    (test : stale.target v=some hit)
    (go : (if hit then mark .revived else actual).Runs v z cost peak) :
    add.Runs u z (probeTime j+1+(cost+1)) (u.size+(probeTime j+1+(cost+1))) :=
  (Routine.seq_runs 0 scan
    (Routine.branch_runs (P:=mark .revived) (Q:=actual) test go)).peak_by_time

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem Ready.insert (rates : Clocks) (big : 256≤j) (old : Ready u frame past a fee R n)
    (arg : Given u p) (fresh : p∉a.data.live ∪ R) (lim : n≤2^(j+1))
    (room : Within j (a.data.count+R.card+1)) :
    ∃v w,∃b : State hs baseHeap j,∃q future T,
      add.Runs u v w (u.size+w) ∧ Ready v frame future b q T (n+1) ∧
      b.data.live ∪ T=Insert.insert p (a.data.live ∪ R) ∧ b.data.count+T.card=a.data.count+R.card+1 ∧
      pendingPoints b future=pendingPoints a past ∧
      w+credit rates b q future T≤credit rates a fee past R+insertPrice rates hs j := by
  have absent : p∉R := fun h => fresh (Finset.mem_union_right _ h)
  have left : p∉a.data.live := fun h => fresh (Finset.mem_union_left _ h)
  obtain ⟨v,i,scan,kept,found,ptr,word⟩ := old.2.lookup arg lim
  by_cases hit : p∈pendingPoints a past
  · have test : stale.target v=some true := by
      simp [stale,Comparison.target,word,ptr,flags,absent,hit,TicketTree.Flags.encode]
    obtain ⟨z,run,_,after⟩ := found.marked .revived
    rw [revive_one] at after
    refine ⟨z,_,a,fee,past,Insert.insert p R,choose scan test run,
      ⟨Finset.insert_subset_iff.mpr ⟨hit,old.1⟩,after⟩,?_,?_,rfl,?_⟩
    · ext q;simp only [Finset.mem_union,Finset.mem_insert];tauto
    · rw [Finset.card_insert_of_notMem absent];omega
    unfold credit insertPrice
    rw [Finset.card_insert_of_notMem absent,Nat.mul_succ]
    omega
  have test : stale.target v=some false := by
    simp [stale,Comparison.target,word,ptr,flags,absent,hit,TicketTree.Flags.encode]
  have lim' := room.weaken (m:=a.data.count+1) (by omega)
  obtain ⟨z,w,q,future,run,_,after,eq,paid⟩ :=
    found.forget.actual rates big (kept.given arg) left lim' hit
  have right := a.add_ok p big lim' left base_mono
  refine ⟨z,_,_,q,future,R,choose scan test run,⟨?_,?_⟩,?_,?_,eq,?_⟩
  · rw [eq];exact old.1
  · rw [eq];exact after
  · rw [right.2.1,Finset.insert_union]
  · rw [right.1];omega
  unfold credit insertPrice
  rw [eq];omega

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
