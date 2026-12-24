module

public import DCH.Hull.ChartBucketRisePatchTicketStamped
import Mathlib.Tactic

/-! Warm insertion keeps postponed marks and endpoint routing intact. The stamp publication adds fifteen machine steps. -/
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


open Slot.Primary.Grove (Archived original)
open Slot.Primary.Grove.Historical (Fresh)
variable {past target : Archived rep j}


private theorem stamp_charge {x t y z : ℕ} (h : x+1591+1+t+y≤z) :
    x+1606+1+t+y≤z+15 := by omega

def appendMarked := Routine.seq (port 0) (handoff wires.add bank.insertStamped) finish
set_option maxRecDepth 4096 in
theorem Stored.add_marked
    (old : Stored a s own rest frame c f A q fb (StoredMarks a past))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p) (live : a.data.idx.tree.root≠.empty)
    (none : NoSplits (a.add p big room fresh).ret a.data.idx (emitAdd a p big room fresh).journal.ret)
    (carry : ArchiveStep a p big room fresh past target) :
    let b := (a.add p big room fresh).ret
    ∃t next tail d g B src_ time,
      appendMarked.Runs s t time (s.size+time) ∧
      t.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b t next tail frame d g B src_ fb (StoredMarks b target) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      time+credit N M b (d.potential g b.data.idx)≤
        credit N M a (c.potential f a.data.idx)+insertRate hs N M*(j+1)+15 := by
  let b := (a.add p big room fresh).ret
  let plan := emitAdd a p big room fresh
  obtain ⟨r,after,d,B,go,heap,sep,buf,update,lines,keys,ports,deg⟩ :=
    old.begin_advance p big room fresh arg carry
  obtain ⟨tail,_,entry⟩ :=
    old.resume buf update lines keys live heap sep (ports 1) (ports 2) deg
  have last : b.data.idx=(batch b a.data.idx plan.journal.ret).ret.data :=
    (Journal.add_exact a p big room fresh).index
  obtain ⟨t,next,post,g,B',w,run,out,apart,done,layer_,ready,_,paid⟩ :=
    entry.fit_from big (Receipts.add a p big room fresh) live none
      (clean_publications _ _ (Publications.add a p big room fresh)) limit compareTime last
  have full := Routine.seq_runs (port 0) go run
  rw [same_potential update] at paid
  have bound := insertion_charge N M a p big room fresh _ _ _ (paid.trans
    ((Nat.add_le_add_left (show 8≤48*(j+1)+13 by omega) _).trans_eq (Nat.add_assoc ..).symm))
  refine ⟨t,next,tail,post,g,B',_,_,full.peak_by_time,out,apart,done,layer_,ready,?_⟩
  exact stamp_charge bound


end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
