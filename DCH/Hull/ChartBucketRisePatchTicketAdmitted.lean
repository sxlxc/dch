module

public import DCH.Hull.ChartBucketRisePatchTicketReceipts
import Mathlib.Tactic

/-! Discharge publication preconditions for a complete insertion journal from the prefix receipts and an endpoint count. The machine proof supplies the representation after each prefix. -/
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


theorem Pending.requests
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (large : 256≤j) (issued : Receipts a idx cs) (pub : Publications cs)
    (flat : idx.tree.root=.live 1 z)
    (room : z.2.arity+2*births cs≤2*degree j) :
    Requests a c idx cs ∧ ∃y : Parent,(batch a idx cs).ret.data.tree.root=.live 1 y ∧
      y.2.arity≤z.2.arity+2*births cs := by
  induction cs generalizing c idx s own f A z with
  | nil => exact ⟨trivial,z,flat,Nat.le_add_right ..⟩
  | cons cmd cs ih =>
    obtain ⟨ids,rs,rfl⟩ := pub cmd List.mem_cons_self
    have legal := issued.legal old.registry.forget
    have names := old.registry.naming
    rw [births,Nat.mul_add,←Nat.add_assoc] at room ⊢
    have fits : z.2.arity+2*rs.length≤2*degree c.exponent := by rw [names.2.2];omega
    obtain ⟨allowed,y,eq,arity⟩ :=
      Rise.ChildEdit.Ancestor.InPlacePort.room_warm flat fits ids a.book.tag
    rw [JournalAdapter.project a names.2.1 names.1 names.2.2] at eq
    obtain ⟨u,_,mem,regs,flag⟩ := (driver fitted).flag_runs s
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,done,cont,_⟩ :=
      (old.move mem regs).action fitted flag rfl rfl large (show Allowed a c idx (.publish ids rs)
        from ⟨legal,allowed⟩)
    obtain ⟨tail,last,root_,bound⟩ :=
      ih done issued.tail (fun x hx => pub x (.tail _ hx)) eq (by omega)
    have warm : idx.tree.root≠.empty := by rw [flat];simp
    exact ⟨⟨⟨legal,fun no => (warm no).elim⟩,tail.earlier cont⟩,last,root_,by omega⟩

theorem Pending.accepted
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (large : 256≤j) (issued : Receipts a idx cs) (pub : Publications cs)
    (flat : idx.tree.root=.live 1 z)
    (room : z.2.arity+2*births cs≤2*degree j) :
    Plan a c idx cs ∧ ∃y : Parent,(batch a idx cs).ret.data.tree.root=.live 1 y ∧
      y.2.arity≤z.2.arity+2*births cs := by
  obtain ⟨ok,final⟩ := old.requests large issued pub flat room
  obtain ⟨tag,decode,level⟩ := old.registry.naming
  exact ⟨(ok.fit (.inr ⟨z,flat,le_rfl⟩) decode tag level room).1,final⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
