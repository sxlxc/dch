module

public import DCH.Hull.ChartEpochTicketCleanAdd
public import DCH.Hull.ChartEpochTicketStampExpand
public import DCH.Hull.ChartEpochTicketTreeSpace
import Mathlib.Tactic

/-! Interleave insertions and arbitrary erasures using the marked owner entries. -/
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

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Slot.Primary.Grove.Cleanup (perPath)
open Parametric.Outer Kinetic.Tournament
open LowHistory (Request issued)
namespace DeferredEdits
variable {past : Archived rep j} {R : Finset Point} {xs : List Request}


open Mixed.Forest (Fits Execution unitPrice)

def command (del : Bool) := if del then cleanErase Owner.hidden else stampAdd
abbrev Trace := Execution command

def Small (j n : ℕ) := ∃k,n<degree j^(k+1) ∧ degree j^k<2*rankBudget j

/-- The second set bounds the points still hidden after deletion. It is never computed on the machine. -/
def Allowed (j : ℕ) (S R : Finset Point) (n : ℕ) : List Request → Prop
  | [] => True
  | (false,p)::xs => p∉S ∧ n+1≤2^(j+1) ∧ Fits j (S.card+1) (n+1) ∧ p∉R ∧
      Allowed j (Insert.insert p S) R (n+1) xs
  | (true,p)::xs => p∈S ∧ Small j n ∧ Allowed j (S.erase p) (suspended (S.erase p) (Insert.insert p R)) n xs

theorem clear_before_add (old : StampedChart hs j s frame past a cap fee)
    (inside : Within a past R) (seen : Exposed a.data.live R) :
    outstanding a past=0 := by
  cases old with
  | initial _ _ eq => rw [eq,outstanding_original]
  | live _ _ mark _ => exact inside.clear mark.history seen

theorem clean_price (rates : Rates) (hs : Merger.Spec ops rep φ C) (big : 256≤j) :
    rates.cleanBudget hs j (2*rankBudget j)≤unitPrice rates hs j := by
  have lim : rankBudget j≤j := (epoch_parameters big).2.2.2.1
  have half : j≤2^j := (Nat.lt_two_pow_self).le
  have depth : Nat.log 2 (2*rankBudget j)≤j+1 := by
    have small : 2*rankBudget j≤2^(j+1) := by rw [pow_succ'];exact Nat.mul_le_mul_left 2 (lim.trans half)
    simpa only [Nat.log_pow (by decide : 1<2)] using (Nat.log_mono_right (b:=2) small)
  have path := Nat.mul_le_mul_left 58744 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 lim)
    (Nat.succ_le_succ depth))
  have pos : 0<degree j := by unfold degree;positivity
  have next : 1≤degree j*(degree j+1) := Nat.mul_pos pos (Nat.succ_pos _)
  have large := Nat.mul_le_mul_left 58744 next
  unfold Rates.cleanBudget perPath unitPrice Mixed.eraseAllowance
  rw [Nat.add_comm _ 344,←Nat.add_assoc]
  exact Nat.add_le_add
    ((Nat.add_le_add_left (le_trans (by decide : 344≤58744*1) large) _).trans (Nat.le_add_left ..)) path

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
