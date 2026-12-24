module

public import DCH.Hull.ChartBucketRisePatchTicketPostpone
public import DCH.Hull.ChartEpochTicketCleanQueue
import Mathlib.Tactic

/-! A primary result with the packet outside every packed record can be borrowed as a new immutable input. This also applies after a cleanup rewrites its origin table. -/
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


def Queued (t : Work 105) (c : Config) (cs : List SCall)
    (own q : Rows 6) (fb : FallbackRow) (more : BlockImage j → Prop) (im : BlockImage j) :=
  Shared own q more im ∧
    ReadyQueue c (fixedRows im.blocks im.rows im.mate) fb (t.extra (bank.saved 19)) cs

theorem borrow_queue (cut : A.fallback=some fb)
    (start : Registered bank b idx cs ⟨t.extra,k⟩ c f A (Queued t c cs own q fb more)) :
    ∃B,Buffer b idx cs t k c f A B own q fb more := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,row,book,g,track,trim,separate,contacts,away,
    protect,cert,queue⟩ := start.queue
  obtain rfl := Option.some.inj (protect.cut _ cut)
  have extra := protect.borrow trim.read trim.apart separate away
  refine ⟨borrowed A (fixedRows H w mate) _,older_kept protect extra,rfl,
    ⟨start.joint,start.align,start.valid,start.distinct,v,addr,td,dir,table,ids,x,w,H,mate,_,book,g,
      track,trim,separate,contacts,away,extra,cert.1,queue⟩,?_⟩
  exact cert.2.more (packet_kept cert.1.2)

theorem no_hidden_splits (a : State hs baseHeap j) (p : Point) (big live)
    (miss : ¬Visible a p live) :
    NoSplits (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret := by
  rw [hidden_journal a p big live miss]
  exact trivial

open Slot.Primary.Grove (Archived)
variable {past : Archived rep j}

set_option maxRecDepth 4096 in
theorem Stored.marked_hidden
    (old : Stored a s own rest frame c f A q fb (StoredMarks a past))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (warm : a.data.idx.tree.root≠.empty) (miss : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    ∃u next tail d g B' src₀ time,
      remove.Runs s u time (s.size+time) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b u next tail frame d g B' src₀ fb (StoredMarks b past) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      time+credit N M b (d.potential g b.data.idx)≤
        credit N M a (c.potential f a.data.idx)+removeBudget hs N M j := by
  obtain ⟨r,after,B,go,heap,sep,buf,update,ports,deg⟩ :=
    old.begin_hidden p big live arg miss
  obtain ⟨u,next,tail,d,g,B',n,run,out,apart,done,layer_,ready,paid⟩ :=
    old.retire_close limit compareTime p big live warm (no_hidden_splits a p big live miss)
      buf update heap sep ports deg
  have full := Routine.seq_runs (port 0) go run
  refine ⟨u,next,tail,d,g,B',_,_,full.peak_by_time,out,apart,done,layer_,ready,?_⟩
  unfold removeBudget
  omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
