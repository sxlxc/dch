module

public import DCH.Hull.ChartEpochTicketTreeHistory
public import DCH.Hull.ChartEpochTicketPeelCapacity
import Mathlib.Tactic

/-! Peak space of mixed updates, including the uncollected records in the epoch arena. -/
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

open Maintenance Perturb Filter
variable {η : ℝ}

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


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open LowHistory (Request Runs result issued)
open Parametric.Outer Kinetic.Tournament
namespace Mixed

namespace Forest

variable {xs : List Request}

/-- The length of any descent is bounded by the logarithm of the
number of issued tickets in the epoch. This bounds the whole request. -/
def unitPrice (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  rates.insertBudget hs*(j+1)+eraseAllowance rates hs j+58744*((2*j)*(j+2))

theorem bill_le (rates : Rates) (hs : Merger.Spec ops rep φ C)
    (big : 256≤j) {S : Finset Point} {n : ℕ} (room : n≤2^(j+1)) (ok : Allowed j S n xs) :
    bill rates hs j n xs ≤ unitPrice rates hs j * xs.length := by
  induction xs generalizing S n with
  | nil => simp [bill]
  | cons req xs ih =>
    obtain ⟨del,p⟩ := req
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    cases del with
    | false =>
      obtain ⟨_,next,_,tail⟩ := ok
      rw [bill]
      refine Nat.add_le_add ?_ (ih next tail)
      unfold unitPrice
      omega
    | true =>
      obtain ⟨_,_,tail⟩ := ok
      have depth : Nat.log 2 n≤j+1 := by
        simpa only [Nat.log_pow (by decide : 1<2)] using (Nat.log_mono_right (b:=2) room)
      have small : rankBudget j≤j := (epoch_parameters big).2.2.2.1
      rw [bill]
      refine Nat.add_le_add ?_ (ih room tail)
      unfold highBudget unitPrice
      refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left 2 small) (Nat.succ_le_succ depth)))
      unfold eraseAllowance
      omega

theorem price_capped (rates : Rates) (hs : Merger.Spec ops rep φ C) :
    Capped (unitPrice rates hs) 10 :=
  (((Capped.const (rates.insertBudget hs)).mul (Capped.linear.add (Capped.const 1))).add
    (Capped.erase rates hs)).add
    ((Capped.const 58744).mul (((Capped.const 2).mul Capped.linear).mul (Capped.linear.add (Capped.const 2))))

private theorem square_le {a b : ℕ} (le : a^2≤b^2) : a≤b := by
  by_contra! gt
  exact Nat.not_le.mpr (Nat.pow_lt_pow_left gt (by decide)) le

theorem trace_cost {n : ℕ} (big : 256≤j) (small : n^2≤2^j) :
    j^10*n≤2^j := by
  have power : j^20≤2^j :=
    (Nat.pow_le_pow_right (show 0<j by omega) (show 20≤32 by decide)).trans (Capped.thirty_two big)
  apply square_le
  rw [show (j^10*n)^2=j^20*n^2 by ring,pow_two (2^j)]
  exact Nat.mul_le_mul power small

/-- One bound for every prefix, even if the caller interleaves deletions,
reinsertions and carries. The condition on the total work allows the whole trace to fit before a sweep. -/
theorem space (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → ∀{s : Work 105},Cold s j →
      ∀xs : List Request,Allowed j ∅ 0 xs → j^10*xs.length≤2^j →
      ∃t w,∃ b : State hs baseHeap j,∃m q,
        Trace s t w (rate*2^j+s.heap.keys.card) xs ∧
        RootedChart hs j t s.heap (forest b) b m q ∧
        b.data.live=LowHistory.result ∅ xs ∧ b.data.count=issued 0 xs ∧
        w+measured.fullCredit b q≤measured.credit (startState hs j) 0+bill measured hs j 0 xs := by
  obtain ⟨C,unit⟩ := price_capped measured hs
  refine ⟨initialRate measured hs*4+C,?_⟩
  intro j big s old xs ok small
  obtain ⟨t,w,b,m,q,run,ready,set_,count,paid⟩ := start hs big old ok
  have charge := bill_le measured hs big (Nat.zero_le _) ok
  have bound : bill measured hs j 0 xs≤C*2^j := by
    apply (charge.trans (Nat.mul_le_mul_right _ (unit j big))).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ small
  have real_ := actual_work measured hs b big paid
  have amount : w≤(initialRate measured hs*4+C)*2^j := by
    rw [Nat.add_mul,Nat.mul_assoc]
    exact real_.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (quartic big))) bound)
  refine ⟨t,w,b,m,q,run.enlarge ?_,ready,set_,count,paid⟩
  rw [Nat.add_comm s.size]
  exact Nat.add_le_add_right amount _

theorem quartic_length (big : 256≤j) (size : xs.length≤j^4) : j^10*xs.length≤2^j := by
  have le := Nat.mul_le_mul_left (j^10) size
  rw [←pow_add] at le
  exact le.trans ((Nat.pow_le_pow_right (by omega) (show 10+4≤32 by decide)).trans
    (Capped.thirty_two big))

end Forest

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
