module

public import DCH.Hull.ChartBucketRisePatchTicketCalls
public import DCH.Hull.ChartEpochTicketTreeSpace
import Mathlib.Tactic

/-! Bound the physical peak, including query paths. The allowance depends on the issued updates and is independent of the number of intervening queries. -/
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

open Mixed.Forest.Session (Action ProgramCalls)
local notation "edits" => Mixed.Forest.Session.updates
variable {u : DeskState} {ops₀ : List Action}

open Mixed (Capped)

theorem quota_capped : Capped (fun j => quota j true) 10 :=
  (Capped.linear.add (Capped.const 1)).add
    (((Capped.linear.pow 4).mul Capped.quartic_log).pow 2)

theorem bill_le (j : ℕ) (xs : List Request) :
    bill j xs≤quota j true*xs.length := by
  induction xs with
  | nil => simp [bill]
  | cons req xs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    refine Nat.add_le_add ?_ ih
    obtain ⟨d,p⟩ := req
    cases d
    · exact Nat.le_add_right ..
    · exact le_rfl

private theorem peak_estimate {start rate q ops path len x w : ℕ}
    (bound : w≤start*(4*j^4)+rate*ops)
    (sum : ops≤q*j^10*len) (small : j^10*len≤2^j)
    (big : 256≤j) :
    x+w+path*j≤x+(start*4+rate*q+path)*2^j := by
  rw [Nat.mul_assoc] at sum
  have le := sum.trans (Nat.mul_le_mul_left _ small)
  have first := Nat.mul_le_mul_left start (Nat.mul_le_mul_left 4 (Mixed.quartic big))
  have next := Nat.mul_le_mul_left rate le
  have query := Nat.mul_le_mul_left path (show j≤2^j from Nat.lt_two_pow_self.le)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  omega

set_option maxRecDepth 4096 in
theorem session_space (hs : Merger.Spec ops rep φ C)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M) :
    ∃c,∀{j : ℕ} (big : 256≤j) {u : DeskState} (_ : Cold (inside u) j)
      (ops₀ : List Action),Input j ∅ ∅ 0 (edits ops₀) →
      Shallow (replay big (startState hs j) (edits ops₀)).data.idx →
      j^10*(edits ops₀).length≤2^j →
      let b := replay big (startState hs j) (edits ops₀)
      ∃v w fresh fee T,
        ProgramCalls command j (u.size+c*2^j) ∅ u v w ops₀ ∧
        MarkedEditor hs j (inside v) u.heap fresh b fee ∧
        DeferredEdits.Within b fresh T ∧
        b.data.live=LowHistory.result ∅ (edits ops₀) ∧ b.data.count=LowHistory.issued 0 (edits ops₀) ∧
        w+cleanCredit N M (j^4) b fee fresh≤
          credit N M (startState hs j) 0+price hs N M*bill j (edits ops₀) := by
  obtain ⟨q,bound⟩ := quota_capped
  let path := 40*(36*baseHeap.factor+13)
  refine ⟨startRate hs N M*4+price hs N M*q+path,?_⟩
  intro j big u start ops₀ ok flat small
  obtain ⟨v,w,fresh,fee,T,run,ready,scope,live,count,paid,work⟩ :=
    calls_from_empty hs big start limit compareTime ok flat
  have sum := (bill_le j (edits ops₀)).trans (Nat.mul_le_mul_right _ (bound j big))
  refine ⟨v,w,fresh,fee,T,run.enlarge ?_,ready,scope,live,count,paid⟩
  have eq : pathTime j=path*j := (Nat.mul_assoc ..).symm
  rw [eq]
  exact peak_estimate work sum small big

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
