module

public import DCH.Hull.ChartBucketRisePatchTicketRequest
import Mathlib.Tactic

/-! A concrete trace of mixed insertions and deletions. The proof composes executions on the heap left by the preceding operation and the same protected frame. -/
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


open Slot.Primary.Grove (Archived original)
open Slot.Primary.Grove.Historical (Fresh)
variable {past target : Archived rep j}


open Slot.Primary.Grove.Cleanup (perPath)
open LowHistory (Request issued)
open Mixed.Forest (Execution)
open DeferredEdits (suspended)
variable {big : 256≤j} {R T : Finset Point} {xs : List Request} {del : Bool}


private theorem telescope {w t x y z l m : ℕ} (a : w+y≤x+l) (b : t+z≤y+m) :
    w+t+z≤x+(l+m) := by omega

set_option maxRecDepth 4096 in
theorem MarkedEditor.execute
    (old : MarkedEditor hs j s frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (inside : DeferredEdits.Within a past R) (ok : Enabled big n a R xs) :
    ∃t w,∃b : State hs baseHeap j,∃fresh price,
      Execution command s t w (s.size+w) xs ∧
      MarkedEditor hs j t frame fresh b price ∧
      b.data.live=LowHistory.result a.data.live xs ∧ b.data.count=issued a.data.count xs ∧
      w+cleanCredit N M n b price fresh≤
        cleanCredit N M n a fee past+total hs N M j n xs := by
  induction ok generalizing s past fee with
  | nil => exact ⟨s,0,_,_,_,⟨rfl,rfl,le_rfl⟩,old,rfl,rfl,by simp [total]⟩
  | @step a b R T x xs move _ ih =>
    obtain ⟨del,p⟩ := x
    obtain ⟨u,new_,price,time,run,next,within,paid⟩ := old.command_runs limit compareTime inside move
    obtain ⟨t,w,y,fresh,fee',loop,done,live,count,bill⟩ := ih next within
    rw [move.effect.1] at live
    rw [move.effect.2] at count
    exact ⟨t,time+w,y,fresh,fee',loop.prepend run,done,live,count,telescope paid bill⟩

theorem execute_from_empty
    (hs : Merger.Spec ops rep φ C) (start : Cold s j)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (ok : Enabled big n (startState hs j) ∅ xs) :
    ∃t w,∃b : State hs baseHeap j,∃fresh price,
      Execution command s t w (s.size+w) xs ∧
      MarkedEditor hs j t s.heap fresh b price ∧
      b.data.live=LowHistory.result ∅ xs ∧ b.data.count=issued 0 xs ∧
      w+cleanCredit N M n b price fresh≤
        credit N M (startState hs j) 0+total hs N M j n xs := by
  have old : MarkedEditor hs j s s.heap (original (startState hs j)) (startState hs j) 0 :=
    .initial start rfl
  obtain ⟨t,w,b,fresh,price,go,done,live,count,bill⟩ :=
    old.execute limit compareTime (DeferredEdits.from_original _) ok
  refine ⟨t,w,b,fresh,price,go,done,live,count,?_⟩
  simpa only [cleanCredit,outstanding_original,Nat.zero_mul,Nat.add_zero] using bill

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
