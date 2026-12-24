module

public import DCH.Hull.ChartBucketRisePatchTicketCold
public import DCH.Hull.ChartBucketRisePatchPortRoomBatch
import Mathlib.Tactic

/-! A journal that starts with a single page and fits the worst-case count of new endpoints needs no structural split assumptions. -/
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


open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort (room_cold room_warm)

def Logical (a : State hs baseHeap j) (c : Config) (idx : Buckets.Epoch) : SCall → Prop
  | .publish ids rs => Buckets.Stream.Legal c idx ids a.book.tag rs ∧ (idx.tree.root=.empty → rs≠[])
  | .erase l => Allowed a c idx (.erase l)

def Requests (a : State hs baseHeap j) (c : Config) (idx : Buckets.Epoch) : List SCall → Prop
  | [] => True
  | cmd::cs => Logical a c idx cmd ∧ Requests a c (one a idx cmd).ret.data cs

def births : List SCall → ℕ
  | [] => 0
  | .publish _ rs :: cs => rs.length+births cs
  | .erase _ :: cs => births cs

def Room (idx : Buckets.Epoch) (cap : ℕ) :=
  idx.tree.root=.empty ∨ ∃z : Parent,idx.tree.root=.live 1 z ∧ z.2.arity≤cap

theorem Room.one_fit (old : Room idx cap) (decode : c.point=a.book.decode)
    (tag : c.tag=a.book.tag) (level : c.exponent=j)
    (logical : Logical a c idx (.publish ids rs))
    (bound : cap+2*rs.length≤2*degree j) :
    Allowed a c idx (.publish ids rs) ∧
      Room (one a idx (.publish ids rs)).ret.data (cap+2*rs.length) := by
  rw [Logical] at logical
  rw [Allowed,←JournalAdapter.project a decode tag level]
  rw [←level] at bound
  rcases old with empty|⟨z,live,arity⟩
  · cases rs with
    | nil => exact False.elim (logical.2 empty rfl)
    | cons rep tail =>
      obtain ⟨accept,y,eq,size⟩ := room_cold empty logical.1
        ((Nat.le_add_left _ _).trans bound)
      exact ⟨⟨logical.1,accept⟩,.inr ⟨y,eq,size.trans (Nat.le_add_left _ _)⟩⟩
  · obtain ⟨accept,y,eq,size⟩ := room_warm (c:=c) (rs:=rs) live (by omega) ids a.book.tag
    exact ⟨⟨logical.1,accept⟩,.inr ⟨y,eq,by omega⟩⟩

theorem Requests.fit (valid : Requests a c idx cs) (old : Room idx cap)
    (decode : c.point=a.book.decode) (tag : c.tag=a.book.tag) (level : c.exponent=j)
    (bound : cap+2*births cs≤2*degree j) :
    Plan a c idx cs ∧ Room (batch a idx cs).ret.data (cap+2*births cs) := by
  induction cs generalizing idx cap with
  | nil => exact ⟨trivial,by simp only [births,Nat.mul_zero,Nat.add_zero];exact old⟩
  | cons cmd cs ih =>
    rw [Requests] at valid
    rw [Plan]
    cases cmd with
    | erase l =>
      rw [births] at bound ⊢
      obtain ⟨tail,last⟩ := ih valid.2 (show Room (one a idx (.erase l)).ret.data cap from old) bound
      exact ⟨⟨valid.1,tail⟩,last⟩
    | publish ids rs =>
      rw [births,Nat.mul_add,←Nat.add_assoc] at bound ⊢
      obtain ⟨head,room⟩ := old.one_fit decode tag level valid.1 ((Nat.le_add_right _ _).trans bound)
      obtain ⟨tail,last⟩ := ih valid.2 room bound
      exact ⟨⟨head,tail⟩,last⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
