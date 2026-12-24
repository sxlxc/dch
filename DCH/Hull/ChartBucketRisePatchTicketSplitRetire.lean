module

public import DCH.Hull.ChartBucketRisePatchTicketSplitAppend
import Mathlib.Tactic

/-! Close an erasure through the same split-capable publication loop as a warm insertion. -/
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


def splitRemove := Routine.seq (port 0)
  (RegisterMap.program (bank.cleanup Owner.hidden) mapped) splitFinish

set_option maxRecDepth 4096 in
theorem Stored.split_retire
    (old : Stored a (narrow wide) own rest frame c f A q fb keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live)
    (warm : a.data.idx.tree.root≠.empty)
    (ok : Splittable (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret)
    (front : (bank.cleanup Owner.hidden).Runs (narrow wide) t n cap)
    (post : t.heap=k ∪ frame) (dis : k.Disjoint frame)
    (buf : Buffer (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret
      t k c f A B own q fb more)
    (update : Admission c c f (own ∪ rest) k)
    (ports : ∀i,t.extra (operand 105 i)=(narrow wide).extra (operand 105 i))
    (deg : t.extra (degreeLane 105)=(narrow wide).extra (degreeLane 105)) :
    let b := (a.erase p big live).ret
    ∃u next tail d g B' time,
      splitRemove.Runs wide u (n+1+time) (wide.size+(n+1+time)) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b (narrow u) next tail frame d g B' (sourceRows B own q) fb more ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      time+credit (splitRate N M) M b (splitBalance M j d g b.data.idx)≤
        credit (splitRate N M) M a (splitBalance M j c f a.data.idx)+retireBudget hs (splitRate N M) M j := by
  let b := (a.erase p big live).ret
  let plan := emitErase a p big live
  obtain ⟨v,first,rfl⟩ := lift_runs wide front
  obtain ⟨tail,_,entry⟩ := old.resume buf update (fun _ hi => ⟨hi,rfl⟩) ⟨rfl,fun _ => rfl,rfl⟩
    warm post dis (ports 1) (ports 2) deg
  have last : b.data.idx=(batch b a.data.idx plan.journal.ret).ret.data :=
    (erase_exact a p big live).index
  obtain ⟨u,next,d,g,B',w,run,out,apart,done,layer_,ready,paid⟩ :=
    entry.split_finish limit compareTime big (Receipts.erase a p big live) warm ok
      (clean_erase a p big live) last
  have full := Routine.seq_runs (port 0) first run
  exact ⟨u,next,tail,d,g,B',_,full.peak_by_time,out,apart,done,layer_,ready,
    retire_charge (splitRate N M) M a p big live _ _ _ (queue_widen paid)⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
