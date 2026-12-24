module

public import DCH.Hull.ChartBucketRisePatchCascadeLogFinish
import Mathlib.Tactic

/-! The log from a visible nonleaf deletion contains precisely the pending keys removed by this call. The paid clock includes all log records. -/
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

private theorem log_pay {x y w fee l m r j z unpaid steps funds u v k : ℕ}
    (paid : w+y≤x+fee)
    (cleanup : z+22*r+unpaid+13834*r+13944*steps≤funds+298)
    (prior : l≤2*j) (now : m≤l+r) (released : u+steps*k=v)
    (bill : funds≤(steps+1)*k) :
    (Epoch.Registry.rate+48)*(j+1)+8*j+35*l+189*m+255+z+22*r+34*steps+1+w+(y+u)≤
      x+v+(fee+(Epoch.Registry.rate+48)*(j+1)+456*j+554+k) := by
  rw [Nat.succ_mul] at bill
  omega

set_option maxRecDepth 4096 in
theorem Stored.log_visible
    (old : Stored a (narrow wide) own rest frame c f A q fb (StoredMarks a past))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument (narrow wide) p)
    (warm : a.data.idx.tree.root≠.empty) (allowed : CascadePermitted a p big live n)
    (seen : Visible a p live) (high : ¬Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    ∃u next tail d g B' src₀ time fresh status ps,
      loggedCascade.Runs (recordState wide .nil) (recordState u status) time (wide.size+time) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b (narrow u) next tail frame d g B' src₀ fb (StoredMarks b fresh) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      ps.Nodup ∧ ps.toFinset=pendingPoints a past \ pendingPoints b fresh ∧
      Log u.heap status ps ∧ pendingPoints b fresh=pendingPoints a past \ ps.toFinset ∧
      time+cascadeCredit N M n b (d.potential g b.data.idx) fresh≤
        cascadeCredit N M n a (c.potential f a.data.idx) past+(cascadeBase hs N M j+perPath n) := by
  obtain ⟨short,size⟩ := allowed seen high
  obtain ⟨r,after,head,bs,block,B,status,go,heap,sep,buf,update,ports,deg,msg,taken,bill⟩ :=
    old.begin_log p big live arg seen high short
  obtain ⟨u,next,tail,d,g,B',w,run,out,apart,done,layer_,ready,paid⟩ :=
    old.finish_log limit compareTime p big live warm go heap sep buf update ports deg
  have lim : rankBudget j≤j := (epoch_parameters big).2.2.2.1
  have bound : (Owner.Solo.prior a p live).length≤2*j :=
    Nat.le_trans (Nat.le_of_lt short) (Nat.mul_le_mul_left 2 lim)
  rw [msg.before.mass _ (Slot.target_active a p live)] at size
  have range := (msg.limits size).1
  have spent := congrArg (fun m => m*perPath n) (msg.released big)
  simp only [Nat.add_mul] at spent
  obtain ⟨done_,logs⟩ := done.take_log
  obtain ⟨nd,diff,left⟩ := msg.pending_diff big taken done_.history
  refine ⟨u,next,tail,d,g,B',_,_,_,_,_,run,out,apart,done_,layer_,ready,nd,diff,logs,left,
    log_pay paid bill bound (changed_bound a p big live) spent range⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
