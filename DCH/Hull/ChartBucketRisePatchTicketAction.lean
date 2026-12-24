module

public import DCH.Hull.ChartBucketRisePatchTicketPlan
import Mathlib.Tactic

/-! One dispatcher step handles publication or erasure, preserving both the physical and logical preconditions of the tail. -/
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


set_option maxRecDepth 4096 in
theorem Pending.action
    (old : Pending a idx (cmd::cs) s own rest frame c f A q fb keep)
    (onSplit : Local) (flag : (driver onSplit).Guard s)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (ok : Allowed a c idx cmd) :
    let G := driver onSplit
    let out := one a idx cmd
    ∃i row t next d g B work peak,
      s.extra G.cursor=.ptr i ∧ (own ∪ rest).lookup i=some row ∧
      decide (row 1=.nil)=Driver.kind cmd ∧
      (G.callee cmd).Runs (G.loaded s i row) t work peak ∧
      Pending a out.ret.data cs t next rest frame d g B q fb keep ∧
      Buckets.Continuation c d q q fb ∧
      work+d.potential g out.ret.data≤c.potential f idx+extraCost M a c idx cmd+rate N M*out.time := by
  have positive := one_pos a idx cmd
  cases cmd with
  | erase l =>
    obtain ⟨i,row,t,g,n,next,ptr,rd,kind,call,done,_,paid⟩ := old.erase onSplit ok
    refine ⟨i,row,t,next,c,g,A,n,_,ptr,rd,kind,call,done,Buckets.Continuation.id ..,?_⟩
    have more := Nat.mul_le_mul_left 198 positive
    dsimp only [extraCost,rate]
    rw [Nat.add_mul];omega
  | publish ids rs =>
    rw [Allowed] at ok
    obtain ⟨i,row,t,post,g,e,n,next,ptr,rd,tag,call,_,_,state,done,_,_,_,paid⟩ :=
      old.step onSplit flag limit compareTime large ok.1 ok.2
    refine ⟨i,row,t,next,_,g,_,_,_,ptr,rd,by simp [tag,Driver.kind],call,done,
      state.resume.trans (extra_resume post e q fb),?_⟩
    rw [allowance_eq state.resume] at paid
    dsimp only [extraCost,rate]
    have more := Nat.mul_le_mul_right (one a idx (.publish ids rs)).time (by omega :
      JournalAdapter.InPlace.multiplier N M+15≤JournalAdapter.InPlace.multiplier N M+198)
    omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
