module

public import DCH.Hull.ChartBucketRisePatchTicketSplitRetire
import Mathlib.Tactic

/-! Visible erasure repairs the marked block and pays for the entire resulting publication. -/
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


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
open Perturb Filter
open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier
variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}

open Slot.Primary
open Grove (Archived ArchivedForest original)
open Grove.Historical (Fresh)
open Grove.Cleanup (perPath time space Bill)
variable {past target : Archived rep j} {big : 256≤j} {live : p∈a.data.live}
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
local notation "lift_runs" => JournalAdapter.InPlace.Expanded.bank_runs

def splitCredit (N M n : ℕ) (a : State hs baseHeap j) (fee : ℕ) (past : Archived rep j) :=
  cleanCredit (splitRate N M) M n a (fee+reserveSplit M j a.data.idx) past

def SplitPermitted (a : State hs baseHeap j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (n : ℕ) :=
  Visible a p live → ¬Owner.rankZero a p live →
    Owner.Solo.Short a p live ∧
    (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight≤n ∧
    Splittable (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret

theorem Permitted.weaken (ok : Permitted a p big live n) : SplitPermitted a p big live n := by
  intro seen high
  obtain ⟨short,small,path⟩ := ok seen high
  exact ⟨short,small,path.splittable⟩

private theorem clean_pay {x y w fee l m r j z unpaid steps funds u v k : ℕ}
    (paid : w+y≤x+fee)
    (cleanup : z+22*r+unpaid+13834*r+13944*steps≤funds+298)
    (prior : l≤2*j) (now : m≤l+r) (released : u+steps*k=v)
    (bill : funds≤(steps+1)*k) :
    (Epoch.Registry.rate+48)*(j+1)+8*j+35*l+189*m+255+z+22*r+1+w+(y+u)≤
      x+v+(fee+(Epoch.Registry.rate+48)*(j+1)+456*j+554+k) := by
  rw [Nat.succ_mul] at bill
  omega

set_option maxRecDepth 4096 in
theorem Stored.split_visible
    (old : Stored a (narrow wide) own rest frame c f A q fb (StoredMarks a past))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument (narrow wide) p)
    (warm : a.data.idx.tree.root≠.empty) (allowed : SplitPermitted a p big live n)
    (seen : Visible a p live) (high : ¬Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    ∃u next tail d g B' src₀ time fresh,
      splitRemove.Runs wide u time (wide.size+time) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b (narrow u) next tail frame d g B' src₀ fb (StoredMarks b fresh) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      (∀i,(fresh i).lines⊆(past i).lines) ∧
      time+splitCredit N M n b (d.potential g b.data.idx) fresh≤
        splitCredit N M n a (c.potential f a.data.idx) past+(cleanBase hs (splitRate N M) M j+perPath n) := by
  obtain ⟨short,size,ok⟩ := allowed seen high
  obtain ⟨r,after,head,bs,block,B,go,heap,sep,buf,update,ports,deg,msg,bill⟩ :=
    old.begin_clean p big live arg seen high short
  obtain ⟨u,next,tail,d,g,B',w,run,out,apart,done,layer_,ready,paid⟩ :=
    old.split_retire limit compareTime p big live warm ok go heap sep buf update ports deg
  have lim : rankBudget j≤j := (epoch_parameters big).2.2.2.1
  have bound : (Owner.Solo.prior a p live).length≤2*j :=
    Nat.le_trans (Nat.le_of_lt short) (Nat.mul_le_mul_left 2 lim)
  rw [msg.before.mass _ (Slot.target_active a p live)] at size
  have range := (msg.limits size).1
  have spent := congrArg (fun m => m*perPath n) (msg.released big)
  simp only [Nat.add_mul] at spent
  refine ⟨u,next,tail,d,g,B',_,_,_,run,out,apart,done,layer_,ready,?_,
    clean_pay paid bill bound (changed_bound a p big live) spent range⟩
  intro i
  by_cases h : i=Slot.target a p live
  · subst i;rw [Function.update_self];exact msg.subset.trans (Finset.erase_subset ..)
  rw [Function.update_of_ne h]

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
