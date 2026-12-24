module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditPublish
public import DCH.Hull.ChartBucketRisePatchTicketSplitAction
import Mathlib.Tactic

/-! A journal command at any tree height. Only erasure needs the local cleanliness condition. -/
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
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier

open Rise.Adapter.FullEdit (accountIndex)
set_option maxRecDepth 4096 in
theorem Pending.cascade_action
    (old : Pending a idx (cmd::cs) (narrow wide) own rest frame c f A q fb keep)
    (flag : cascadeDriver.Guard wide)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (issued : Receipts a idx (cmd::cs))
    (live : idx.tree.root≠.empty) (clean : Clean a idx (cmd::cs)) :
    let G := cascadeDriver
    let out := one a idx cmd
    ∃i row t next d g B work peak,
      wide.extra G.cursor=.ptr i ∧ (own ∪ rest).lookup i=some row ∧
      decide (row 1=.nil)=Driver.kind cmd ∧
      (G.callee cmd).Runs (G.loaded wide i row) t work peak ∧
      Pending a out.ret.data cs (narrow t) next rest frame d g B q fb keep ∧
      work+cascadeBalance M j d g out.ret.data≤cascadeBalance M j c f idx+
        priceMultiple M * item M (bookConfig a.book j) idx cmd+cascadeRate N M*out.time := by
  cases cmd with
  | publish ids rs =>
    exact old.cascade_publish flag limit compareTime large issued live
  | erase l =>
    obtain ⟨i,row,t,g,n,next,ptr,rd,kind,call,done,_,paid⟩ := old.erase fitted clean.1
    change temp.remove.Runs (narrowDriver.loaded (narrow wide) i row) t n _ at call
    rw [←cascade_loaded] at call
    obtain ⟨v,go,rfl⟩ := JournalAdapter.InPlace.Expanded.bank_runs _ call
    change (narrow wide).extra (bank.saved 19)=_ at ptr
    rw [cascade_cursor] at ptr
    refine ⟨i,row,v,next,c,g,A,n,_,ptr,rd,kind,go,done,?_⟩
    have more := Nat.mul_le_mul_left 198 (one_pos a idx (.erase l))
    have same : Rise.splitFund M j (one a idx (.erase l)).ret.data=Rise.splitFund M j idx := rfl
    dsimp only [cascadeBalance,item,cascadeRate]
    rw [Nat.add_mul,same]
    have add : charge j ≤ priceMultiple M * charge j :=
      Nat.le_mul_of_pos_left _ (by unfold priceMultiple;omega)
    change _≤_+priceMultiple M*charge j+_
    omega


end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
