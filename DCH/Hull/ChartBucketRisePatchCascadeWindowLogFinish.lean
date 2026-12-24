module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowLogQueue
public import DCH.Hull.ChartBucketRisePatchCascadeLogFinish
import Mathlib.Tactic

/-! Discharge all journal commands for this physical call on the same controller store. -/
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

theorem Stored.take_window_log {bs : List Bill}
    (old : Stored a s own rest frame c f A q fb (WithWindowLog a past tag bs)) :
    Stored a s own rest frame c f A q fb (Stamped a past) ∧
      Log s.heap tag (bs.map Bill.point).reverse := by
  obtain ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,ok,guard_,fleet,
    ⟨marks,logs⟩,shared⟩ := old.housed
  refine ⟨⟨old.heap,old.dis,old.ext,old.serving,
    ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,ok,guard_,fleet,marks,shared⟩,
    old.stop,old.degree_,old.archive,old.small,old.cut,old.saved,old.editor⟩,logs.move ?_⟩
  intro i r rd
  have hit : (own ∪ rest).lookup i=some r := ok.ranks.read _ _ rd
  rw [old.heap,←Finmap.union_assoc,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]

def windowCascade := Routine.seq 0
  (RegisterMap.program windowQueue (Relocate.append mapped 1)) (cascadeFinish.bank 1)

set_option maxRecDepth 4096 in
theorem Stored.finish_window_log
    (old : Stored a (narrow wide) own rest frame c f A q fb keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live)
    (warm : a.data.idx.tree.root≠.empty)
    (front : windowQueue.Runs (recordState (narrow wide) .nil) (recordState t tag) n cap)
    (post : t.heap=k ∪ frame) (dis : k.Disjoint frame)
    (buf : Buffer (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret
      t k c f A B own q fb more)
    (update : Admission c c f (own ∪ rest) k)
    (ports : ∀i,t.extra (operand 105 i)=(narrow wide).extra (operand 105 i))
    (deg : t.extra (degreeLane 105)=(narrow wide).extra (degreeLane 105)) :
    let b := (a.erase p big live).ret
    ∃u next tail d g B' time,
      windowCascade.Runs (recordState wide .nil) (recordState u tag) (n+1+time) (wide.size+(n+1+time)) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b (narrow u) next tail frame d g B' (sourceRows B own q) fb more ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      time+weighted N M b (cascadeBalance M j d g b.data.idx)≤
        weighted N M a (cascadeBalance M j c f a.data.idx)+priceMultiple M*retireBudget hs (cascadeRate N M) M j := by
  let b := (a.erase p big live).ret
  let plan := emitErase a p big live
  obtain ⟨v,first,proj⟩ := Relocate.apply (s:=wide) mapped front
  change narrow v=t at proj
  subst t
  obtain ⟨tail,_,entry⟩ := old.resume buf update (fun _ hi => ⟨hi,rfl⟩) ⟨rfl,fun _ => rfl,rfl⟩
    warm post dis (ports 1) (ports 2) deg
  have last : b.data.idx=(batch b a.data.idx plan.journal.ret).ret.data :=
    (erase_exact a p big live).index
  obtain ⟨u,next,d,g,B',w,run,out,apart,done,layer_,ready,paid⟩ :=
    entry.cascade_finish limit compareTime big (Receipts.erase a p big live) warm
      (clean_erase a p big live) last
  have full := Routine.seq_runs 0 first (cascadeFinish.bank_runs (fun _ : Fin 1 => tag) run)
  exact ⟨u,next,tail,d,g,B',_,full.peak_by_time,out,apart,done,layer_,ready,
    cascade_retirement N M a p big live _ _ _ paid⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
