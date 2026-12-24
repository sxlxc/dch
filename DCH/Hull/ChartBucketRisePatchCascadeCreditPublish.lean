module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditStep
import Mathlib.Tactic

/-! The same physical publication and endpoint update satisfy a height-independent charge. -/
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

def cascadeBalance (M j : ℕ) (c : Config) (f : Fleet) (idx : Buckets.Epoch) :=
  c.potential f idx+Rise.splitFund M j idx

def priceMultiple (M : ℕ) := Rise.splitFactor M + 1

def cascadeRate (N M : ℕ) := newRate (accountIndex N) M + 198

set_option maxRecDepth 4096 in
theorem Pending.cascade_publish
    (old : Pending a idx (.publish ids rs::cs) (narrow wide) own rest frame c f A q fb keep)
    (flag : cascadeDriver.Guard wide)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (issued : Receipts a idx (.publish ids rs::cs))
    (live : idx.tree.root≠.empty) :
    let G := cascadeDriver
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let out := one a idx cmd
    ∃i row t next d g B work peak,
      wide.extra G.cursor=.ptr i ∧ (own ∪ rest).lookup i=some row ∧
      decide (row 1=.nil)=Driver.kind cmd ∧
      (G.callee cmd).Runs (G.loaded wide i row) t work peak ∧
      Pending a out.ret.data cs (narrow t) next rest frame d g B q fb keep ∧
      work+cascadeBalance M j d g out.ret.data≤cascadeBalance M j c f idx+
        priceMultiple M * item M (bookConfig a.book j) idx cmd+cascadeRate N M*out.time := by
  have legal := issued.legal old.registry.forget
  obtain ⟨i,row,t,post,g,e,n,next,ptr,rd,tag,go,_,done,move,_,paid⟩ :=
    old.cascade_step flag limit compareTime large legal live
  obtain ⟨name,decode,level⟩ := old.registry.naming
  have big : 256≤c.exponent := by rw [level];exact large
  have facts := separated_plans old.registry.forget issued
  obtain ⟨η,⟨p,sep⟩,work,clock⟩ := (facts.and (paid.and (Rise.published_clock M big))).exists
  have pay := work p sep
  have step := clock p
  rw [JournalAdapter.project a decode name level,level] at step
  have pt : post.point=a.book.decode := move.point.trans decode
  have tn : post.tag=a.book.tag := move.tag.trans name
  have ex : post.exponent=j := move.exponent.trans level
  have eq := same_allowance (d:=bookConfig a.book j) M pt tn ex idx ids rs
  rw [tn] at eq
  rw [eq] at pay
  have eq' := same_allowance (d:=bookConfig a.book j) M decode name level idx ids rs
  rw [name] at eq'
  rw [eq'] at step
  refine ⟨i,row,t,next,_,g,_,_,_,ptr,rd,by simp [tag,Driver.kind],go,done,?_⟩
  dsimp only [cascadeBalance,item,cascadeRate,priceMultiple]
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
  omega


end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
