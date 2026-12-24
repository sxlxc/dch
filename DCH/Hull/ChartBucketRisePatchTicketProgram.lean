module

public import DCH.Hull.ChartBucketRisePatchTicketLoop
public import DCH.Machine.PeakByTime
import Mathlib.Tactic

/-! Run the fixed finite dispatcher from a cold or previously served chart. The aggregate time bound includes every loop test. -/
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


def fitted : Local := Routine.skip _ _

theorem Pending.program_runs
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (ok : Plan a c idx cs) :
    let G := driver fitted
    let out := batch a idx cs
    ∃t next d g B work,
      G.program.Runs s t work (s.size+work) ∧
      Pending a out.ret.data [] t next rest frame d g B q fb keep ∧
      t.extra G.cursor=.nil ∧ Buckets.Continuation c d q q fb ∧
      work+d.potential g out.ret.data≤c.potential f idx+additional M a c idx cs+
        (rate N M+21)*out.time+6 := by
  let G := driver fitted
  obtain ⟨v,start,heap,regs,flag⟩ := G.flag_runs s
  obtain ⟨t,next,d,g,B,work,_,loop_,done,stop,cont,paid⟩ :=
    (old.move heap regs).loop_runs fitted flag limit compareTime large ok
  have full := Routine.seq_runs (port 0) start loop_
  exact ⟨t,next,d,g,B,_,full.peak_by_time,done,stop,cont,by omega⟩

theorem Pending.index
    (old : Pending a idx cs s own rest frame c f A q fb keep) :
    LocalIndex c (own ∪ rest) f idx (s.extra (operand 105 2)) A := by
  refine ⟨own,_,fb,old.archive,old.stable,retain _ _,?_,old.cut⟩
  have small := old.small
  rw [frozen,mask_keys] at small
  exact small

theorem Pending.layer
    (old : Pending a idx cs s own rest frame c f A q fb keep) :
    Layer mutableBase j idx a.book.tag (Arena.project (own ∪ rest)) c.root := by
  have ready := Buckets.LeafPage.lift_archive old.archive (retain own rest)
  have view := ready.index.layer
  rw [old.registry.naming.1,old.registry.naming.2.2] at view
  exact view

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
