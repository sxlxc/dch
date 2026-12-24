module

public import DCH.Hull.ChartBucketRisePatchTicketEvents
import Mathlib.Tactic

/-! On a live hierarchy of any height, the symbolic trace of the actual journal suffices to justify every branch of the fitting driver. -/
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


open Rise.ChildEdit.Ancestor.InPlacePort (splitRecords accepts_iff actual_root)
open Rise (interim)
open Sentinels.Symbolic (Leaf endpoints)
variable {x : Leaf} {xs : List Leaf}

theorem batch_live (a : State hs baseHeap j) (cs : List SCall) (live : idx.tree.root≠.empty) :
    (batch a idx cs).ret.data.tree.root≠.empty := by
  induction cs generalizing idx with
  | nil => exact live
  | cons cmd cs ih => exact ih (one_live a cmd live)

theorem Requests.complete (valid : Requests a c idx cs)
    (point : c.point=a.book.decode) (tag : c.tag=a.book.tag) (level : c.exponent=j)
    (none : NoSplits a idx cs) : Plan a c idx cs := by
  induction cs generalizing idx with
  | nil => trivial
  | cons cmd cs ih =>
    rw [Requests] at valid
    rw [Plan]
    cases cmd with
    | publish ids rs =>
      have found := valid.1
      rw [Logical] at found
      rw [NoSplits] at none
      refine ⟨⟨found.1,?_⟩,ih valid.2 none.2⟩
      rw [accepts_iff,records_eq (d:=bookConfig a.book j) point tag level]
      exact ⟨found.2,none.1⟩
    | erase i =>
      exact ⟨valid.1,ih valid.2 none⟩

theorem Pending.prefixes
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (large : 256≤j) (issued : Receipts a idx cs)
    (live : idx.tree.root≠.empty) (none : NoSplits a idx cs) (clean : Clean a idx cs) :
    Requests a c idx cs := by
  induction cs generalizing c idx s own f A with
  | nil => trivial
  | cons cmd cs ih =>
    have head : Allowed a c idx cmd ∧ Logical a c idx cmd ∧
        NoSplits a (one a idx cmd).ret.data cs ∧ Clean a (one a idx cmd).ret.data cs := by
      cases cmd with
      | erase i => exact ⟨clean.1,clean.1,none,clean.2⟩
      | publish ids rs =>
        rw [NoSplits] at none
        have valid := issued.legal old.registry.forget
        exact ⟨⟨valid,no_split_fits live old.registry none.1⟩,
          ⟨valid,fun no => (live no).elim⟩,none.2,clean⟩
    obtain ⟨u,_,mem,regs,flag⟩ := (driver fitted).flag_runs s
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,done,cont,_⟩ :=
      (old.move mem regs).action fitted flag rfl rfl large head.1
    have tail := ih done issued.tail (one_live a cmd live) head.2.2.1 head.2.2.2
    exact ⟨head.2.1,tail.earlier cont⟩

theorem Pending.plan
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (large : 256≤j) (issued : Receipts a idx cs)
    (live : idx.tree.root≠.empty) (none : NoSplits a idx cs) (clean : Clean a idx cs) :
    Plan a c idx cs := by
  obtain ⟨tag,point,level⟩ := old.registry.naming
  exact (old.prefixes large issued live none clean).complete point tag level none

theorem Pending.fit_from
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (large : 256≤j) (issued : Receipts a idx cs)
    (live : idx.tree.root≠.empty) (none : NoSplits a idx cs) (clean : Clean a idx cs)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (last : a.data.idx=(batch a idx cs).ret.data) :
    let out := batch a idx cs
    ∃t next d g B work,
      finish.Runs s t work (s.size+work) ∧
      t.heap=(next ∪ rest) ∪ frame ∧ (next ∪ rest).Disjoint frame ∧
      Stored a t next rest frame d g B q fb keep ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project (next ∪ rest)) d.root ∧
      a.data.idx.tree.root≠.empty ∧ Buckets.Continuation c d q q fb ∧
      work+d.potential g a.data.idx≤c.potential f idx+supplement M a idx cs+
        (rate N M+21)*out.time+8 := by
  have valid := old.plan large issued live none clean
  obtain ⟨t,next,d,g,B,work,run,heap,sep,stored,layer_,cont,paid⟩ :=
    old.finish_runs limit compareTime large valid last
  obtain ⟨tag,point,level⟩ := old.registry.naming
  rw [additional_posted _ _ point tag level] at paid
  exact ⟨t,next,d,g,B,work,run,heap,sep,stored,layer_,by rw [last];exact batch_live a cs live,cont,paid⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
