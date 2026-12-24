module

public import DCH.Hull.ChartBucketRisePatchTicketErase
import Mathlib.Tactic

/-! The command preconditions concern the symbolic journal and the initial names. They do not assume a physical execution or an intermediate editor. -/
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


def Allowed (a : State hs baseHeap j) (c : Config) (idx : Buckets.Epoch) : SCall → Prop
  | .publish ids rs => Buckets.Stream.Legal c idx ids a.book.tag rs ∧ Accepts c idx rs
  | .erase l => idx.db.links.canonical.owner l=none ∨ ∀u,¬(one a idx (.erase l)).ret.data.db.links.dirty u

def Plan (a : State hs baseHeap j) (c : Config) (idx : Buckets.Epoch) : List SCall → Prop
  | [] => True
  | cmd::cs => Allowed a c idx cmd ∧ Plan a c (one a idx cmd).ret.data cs

def extraCost (M : ℕ) (a : State hs baseHeap j) (c : Config) (idx : Buckets.Epoch) : SCall → ℕ
  | .publish ids rs => allowance M c idx ids a.book.tag rs
  | .erase _ => charge j

def additional (M : ℕ) (a : State hs baseHeap j) (c : Config) (idx : Buckets.Epoch) : List SCall → ℕ
  | [] => 0
  | cmd::cs => extraCost M a c idx cmd+additional M a c (one a idx cmd).ret.data cs

def rate (N M : ℕ) := JournalAdapter.InPlace.multiplier N M+198

theorem Plan.resume (ok : Plan a c idx cs) (cont : Buckets.Continuation c d q q fb) :
    Plan a d idx cs := by
  induction cs generalizing idx with
  | nil => trivial
  | cons cmd cs ih =>
    rw [Plan] at ok ⊢
    refine ⟨?_,ih ok.2⟩
    cases cmd with
    | erase => exact ok.1
    | publish =>
      have allowed := ok.1
      rw [Allowed] at allowed
      exact ⟨cont.logical _ _ _ _ allowed.1,fits_next cont allowed.2⟩

theorem additional_eq (cont : Buckets.Continuation c d q q fb) (M : ℕ) (a : State hs baseHeap j)
    (idx : Buckets.Epoch) (cs : List SCall) :
    additional M a d idx cs=additional M a c idx cs := by
  induction cs generalizing idx with
  | nil => rfl
  | cons cmd cs ih =>
    rw [additional,additional,ih]
    cases cmd with
    | erase => rfl
    | publish => rw [extraCost,extraCost,allowance_eq cont]

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
