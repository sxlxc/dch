module

public import DCH.Hull.ChartBucketRisePatchTicketRepair
import Mathlib.Tactic

/-! For a visible deletion the primary may emit arbitrarily many new lines. Their count is paid by the actual replacement report, even when the resulting hull would not fit in one catalog piece. -/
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


open Grove.Cleanup (perPath)

def cleanBase (hs : Merger.Spec ops rep φ C) (N M j : ℕ) :=
  retireBudget hs N M j + (Epoch.Registry.rate+48)*(j+1)+456*j+554

def cleanCredit (N M n : ℕ) (a : State hs baseHeap j) (bank : ℕ) (past : Archived rep j) :=
  credit N M a bank+outstanding a past*perPath n

private theorem clean_pay {x y w fee l m r j z unpaid steps funds : ℕ}
    (paid : w+y≤x+fee)
    (cleanup : z+22*r+unpaid+13834*r+13944*steps≤funds+298)
    (prior : l≤2*j) (now : m≤l+r) :
    (Epoch.Registry.rate+48)*(j+1)+8*j+35*l+189*m+255+z+22*r+1+w+y+unpaid+
      13645*r+13944*steps≤
      x+(fee+(Epoch.Registry.rate+48)*(j+1)+456*j+554)+funds := by omega

set_option maxRecDepth 4096 in
theorem Stored.repaired
    (old : Stored a s own rest frame c f A q fb (StoredMarks a past))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (warm : a.data.idx.tree.root≠.empty)
    (seen : Visible a p live) (high : ¬Owner.rankZero a p live)
    (small : Owner.Solo.Short a p live)
    (none : NoSplits (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret) :
    let b := (a.erase p big live).ret
    let report := Owner.revealed a p live
    ∃u next tail d g B' src₀ time block head bs,
      remove.Runs s u time (s.size+time) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b u next tail frame d g B' src₀ fb
        (StoredMarks b (Function.update past (Slot.target a p live) block)) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      Settlement a past p live block head bs ∧
      time+credit N M b (d.potential g b.data.idx)+((head::bs).map owed).sum+
        13645*report.length+13944*bs.length≤
        credit N M a (c.potential f a.data.idx)+cleanBase hs N M j+((head::bs).map Bill.credit).sum := by
  obtain ⟨r,after,head,bs,block,B,go,heap,sep,buf,update,ports,deg,tally,bill⟩ :=
    old.begin_clean p big live arg seen high small
  obtain ⟨u,next,tail,d,g,B',n,run,out,apart,done,layer_,ready,paid⟩ :=
    old.retire_close limit compareTime p big live warm none buf update heap sep ports deg
  have full := Routine.seq_runs (port 0) go run
  have lim : rankBudget j≤j := (epoch_parameters big).2.2.2.1
  have bound : (Owner.Solo.prior a p live).length≤2*j :=
    Nat.le_trans (Nat.le_of_lt small) (Nat.mul_le_mul_left 2 lim)
  exact ⟨u,next,tail,d,g,B',_,_,block,head,bs,full.peak_by_time,out,apart,done,layer_,ready,tally,
    clean_pay paid bill bound (changed_bound a p big live)⟩

set_option maxRecDepth 4096 in
theorem Stored.marked_high
    (old : Stored a s own rest frame c f A q fb (StoredMarks a past))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (warm : a.data.idx.tree.root≠.empty)
    (seen : Visible a p live) (high : ¬Owner.rankZero a p live)
    (small : Owner.Solo.Short a p live)
    (cap₀ : (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight≤n)
    (none : NoSplits (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret) :
    let b := (a.erase p big live).ret
    ∃u next tail d g B' src₀ time fresh,
      remove.Runs s u time (s.size+time) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b u next tail frame d g B' src₀ fb (StoredMarks b fresh) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      (∀i,(fresh i).lines⊆(past i).lines) ∧
      time+cleanCredit N M n b (d.potential g b.data.idx) fresh+
          13645*(Owner.revealed a p live).length≤
        cleanCredit N M n a (c.potential f a.data.idx) past+(cleanBase hs N M j+perPath n) := by
  obtain ⟨u,next,tail,d,g,B',src₀,w,block,head,bs,run,heap,sep,done,layer_,ready,msg,bill⟩ :=
    old.repaired limit compareTime p big live arg warm seen high small none
  rw [msg.before.mass _ (Slot.target_active a p live)] at cap₀
  have work := (msg.limits cap₀).1
  rw [Nat.succ_mul] at work
  refine ⟨u,next,tail,d,g,B',src₀,w,_,run,heap,sep,done,layer_,ready,?_,?_⟩
  · intro i
    by_cases h : i=Slot.target a p live
    · subst i;rw [Function.update_self];exact msg.subset.trans (Finset.erase_subset ..)
    rw [Function.update_of_ne h]
  dsimp only [cleanCredit]
  rw [←msg.released big,Nat.add_mul]
  omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
