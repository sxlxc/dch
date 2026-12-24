module

public import DCH.Hull.ChartBucketRisePatchTicketInput
import Mathlib.Tactic

/-! Any fitting marked trace, starting from empty. Queries use the worst-case read routine. The same execution returns the exact logical final state and admits a continuation. -/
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


open Parametric.Outer Kinetic.Tournament
open Mixed.Forest (Fits)
variable {S : Finset Point}

open Mixed.Forest.Session (Action ProgramCalls updates)
variable {u : DeskState} {ops₀ : List Action}

def startRate (hs : Merger.Spec ops rep φ C) (N M : ℕ) :=
  scale N M*symbolicFee hs baseHeap.toVerticalHeap

private theorem retained {scale x y fee w extra keep u v budget : ℕ}
    (paid : w+(fee+scale*v+extra+keep)≤0+scale*u+budget)
    (balance : u≤v+x*y) :
    w≤scale*x*y+budget := by
  have h := Nat.mul_le_mul_left scale balance
  rw [Nat.mul_add,←Nat.mul_assoc] at h
  omega

theorem work_bound (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (a : State hs baseHeap j) (N M : ℕ) {budget w : ℕ}
    (paid : w+cleanCredit N M n a fee past≤credit N M (startState hs j) 0+budget) :
    w≤startRate hs N M*(4*j^4)+budget := by
  rw [cleanCredit,credit,credit,extraCredit.zero (startState hs j) M big rfl rfl,
    Nat.add_zero] at paid
  exact retained paid (((startState hs j).data.empty_bank rfl).trans (a.data.preserved big base_mono))

set_option maxRecDepth 4096 in
theorem calls_from_empty (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (start : Cold (inside u) j) (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (ok : Input j ∅ ∅ 0 (Mixed.Forest.Session.updates ops₀))
    (flat : Shallow (replay big (startState hs j) (Mixed.Forest.Session.updates ops₀)).data.idx) :
    let b := replay big (startState hs j) (Mixed.Forest.Session.updates ops₀)
    ∃v w fresh fee T,
      ProgramCalls command j (u.size+w+pathTime j) ∅ u v w ops₀ ∧
      MarkedEditor hs j (inside v) u.heap fresh b fee ∧
      DeferredEdits.Within b fresh T ∧
      b.data.live=LowHistory.result ∅ (Mixed.Forest.Session.updates ops₀) ∧ b.data.count=LowHistory.issued 0 (Mixed.Forest.Session.updates ops₀) ∧
      w+cleanCredit N M (j^4) b fee fresh≤
        credit N M (startState hs j) 0+price hs N M*bill j (Mixed.Forest.Session.updates ops₀) ∧
      w≤startRate hs N M*(4*j^4)+price hs N M*bill j (Mixed.Forest.Session.updates ops₀) := by
  let a := startState hs j
  have old : MarkedEditor hs j (inside u) u.heap (original a) a 0 := .initial start rfl
  have enabled := (Input.enabled (a:=a) ok flat).2
  obtain ⟨v,w,b,fresh,q,T,run,ready,eq,scope,live,count,paid⟩ :=
    old.session_exact limit compareTime (DeferredEdits.from_original _) enabled
  have zero : cleanCredit N M (j^4) a 0 (original a)=credit N M a 0 := by
    rw [cleanCredit,outstanding_original,Nat.zero_mul,Nat.add_zero]
  rw [zero] at paid
  have price' := paid.trans (Nat.add_le_add_left (total_le hs N M le_rfl _) _)
  subst b
  exact ⟨v,w,fresh,q,T,run,ready,scope,live,count,price',work_bound hs big _ N M price'⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
