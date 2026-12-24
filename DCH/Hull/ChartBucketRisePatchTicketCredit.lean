module

public import DCH.Hull.ChartBucketRisePatchTicketAdmitted
public import DCH.Hull.ChartEpochTicketBudget
public import DCH.Hull.ChartEpochTicketPosted
import Mathlib.Tactic

/-! Charge this driver's publications to the verified history of the same symbolic calls, including dirty tests, searches, line edits and the initial degree computation. -/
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


theorem additional_posted (a : State hs baseHeap j) (M : ℕ)
    (point : c.point=a.book.decode) (tag : c.tag=a.book.tag) (exp : c.exponent=j)
    (idx : Buckets.Epoch) (cs : List SCall) :
    additional M a c idx cs=supplement M a idx cs := by
  induction cs generalizing idx with
  | nil => rfl
  | cons cmd cs ih =>
    rw [additional,ih,supplement,supplement,invoice]
    cases cmd with
    | erase => rfl
    | publish ids rs =>
      rw [extraCost,item]
      have h := same_allowance (d:=bookConfig a.book j) M point tag exp idx ids rs
      rw [tag] at h
      rw [h]
      rfl

def scale (N M : ℕ) := 80075+(rate N M+21)
def credit (N M : ℕ) (a : State hs baseHeap j) (bank : ℕ) :=
  bank+scale N M*a.data.balance+extraCredit a M

def insertRate (hs : Merger.Spec ops rep φ C) (N M : ℕ) :=
  scale N M*Tagged.factor hs baseHeap.toVerticalHeap+(Epoch.Registry.rate+2169)+1653+extraRate M

private theorem combine {start stop pre post x y time primary clock fee add k j price scale v w : ℕ}
    (paid : w+stop≤start+fee+(v+21)*clock+48*(j+1)+13)
    (step : fee+y≤x+add*j)
    (bound : primary+clock≤time)
    (factor : 80075+(v+21)≤scale)
    (cost : time+post≤pre+k*(j+1)) :
    price*(j+1)+80075*primary+1591+1+w+(stop+scale*post+y)≤
      start+scale*pre+x+(scale*k+price+1653+add)*(j+1) := by
  have one := Nat.mul_le_mul_left (v+21) (show clock≤time by omega)
  have two := Nat.mul_le_mul_right time factor
  rw [Nat.add_mul] at two
  have mul := Nat.mul_le_mul_left scale cost
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc] at mul
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_succ add]
  omega

theorem insertion_charge (N M : ℕ) (a : State hs baseHeap j) (p : Point) (big room fresh)
    (before after w : ℕ) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let clock := (batch b a.data.idx plan.journal.ret).time
    w+after≤before+supplement M b a.data.idx plan.journal.ret+(rate N M+21)*clock+48*(j+1)+13 →
    (Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591+1+w+credit N M b after≤
      credit N M a before+insertRate hs N M*(j+1) := by
  intro b plan clock paid
  have size := (add_exact a p big room fresh).price
  change plan.front+clock+1≤(a.add p big room fresh).time at size
  have bounded : plan.primary+clock≤(a.add p big room fresh).time := by
    unfold Journal.Plan.front at size
    omega
  exact combine paid (extraCredit.add a M p big room fresh) bounded le_rfl
    (a.add_ok p big room fresh base_mono).2.2

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
