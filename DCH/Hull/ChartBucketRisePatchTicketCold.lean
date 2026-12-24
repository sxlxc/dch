module

public import DCH.Hull.ChartBucketRisePatchTicketDegree
import Mathlib.Tactic

/-! Open the fitting journal editor directly from the ticket machine, with no degree input supplied by the caller. -/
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


theorem level_of_register
    (old : Registered bank a idx cs ⟨s.extra,h⟩ c f A keep) :
    Header.Level (s.extra wires.header.level) j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,tracked,_⟩ := old.queue
  exact tracked.level

theorem isolated_keep
    (old : Isolated a idx cs s h c f A fb keep) (ports : Preserved s t)
    (side_ : t.extra (operand 105 2)=s.extra (operand 105 2)) :
    Isolated a idx cs t h c f A fb keep := by
  have same := BucketMemory.Native.Transition.id old.registry.joint old.registry.align
  have ready : Registered bank a idx cs ⟨t.extra,h⟩ c f A keep :=
    old.registry.refresh (kept ports) same old.registry.valid old.registry.distinct
  have ptr : t.extra machine.cursor=s.extra machine.cursor := ports.caller cursor
  obtain ⟨_,cut,own,rest,part,apart,arc,sub,stable,queue⟩ := old
  rw [←side_] at stable
  rw [←ptr] at queue
  exact ⟨ready,cut,own,rest,part,apart,arc,sub,stable,queue⟩

def openEditor := Routine.seq (port 0) initEditor finish

set_option maxRecDepth 4096 in
theorem openEditor_runs
    (old : Isolated a idx cs s h c f A fb keep)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (empty : idx.tree.root=.empty) (zero : idx.tree.fresh=0) (blank : c.pages=∅)
    (root : s.extra (operand 105 1)=c.root)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (ok : Plan a c idx cs)
    (last : a.data.idx=(batch a idx cs).ret.data) :
    let out := batch a idx cs
    ∃t next rest d g B q work,
      openEditor.Runs s t work (s.size+work) ∧
      t.heap=(next ∪ rest) ∪ frame ∧ (next ∪ rest).Disjoint frame ∧
      Stored a t next rest frame d g B q fb keep ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project (next ∪ rest)) d.root ∧
      Buckets.Continuation c d q q fb ∧
      work+d.potential g a.data.idx≤c.potential f idx+additional M a c idx cs+
        (rate N M+21)*out.time+48*(j+1)+13 := by
  obtain ⟨u,setup,heap,ports,same,deg⟩ := initEditor_runs s large (level_of_register old.registry)
  have reg := isolated_keep old ports (same 2)
  obtain ⟨own,rest,_,input⟩ := cold reg (heap.trans eq) dis empty zero blank ((same 1).trans root) deg
  obtain ⟨t,next,d,g,B,work,run,after,sep,done,layer_,cont,paid⟩ :=
    input.finish_runs limit compareTime large ok last
  exact ⟨t,next,rest,d,g,B,_,_,(Routine.seq_runs (port 0) setup run).peak_by_time,after,sep,done,
    layer_,cont,by omega⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
