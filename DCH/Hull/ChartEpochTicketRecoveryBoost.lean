module

public import DCH.Hull.ChartEpochTicketRecoveryLimit
import Mathlib.Tactic

/-! Keep the square of the secondary deletion cost explicit. All other
terms in the physical deletion charge have degree at most five in the exponent. -/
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
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request)
open Mixed.Forest.Session (Action)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}

open Mixed (actual_work initialRate quartic Capped)
open Mixed.Forest (price_capped quartic_length)
variable {xs : List Request}

def slope (r : Rates) (hs : Merger.Spec ops rep φ C) :=
  r.scale*Tagged.factor hs baseHeap.toVerticalHeap+extraRate r.comparison

def overhead (r : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  r.insertBudget hs*(j+1)+(removePrice j+r.scale*Tagged.factor hs baseHeap.toVerticalHeap*(j+1)+
    primaryTime j+5212*j+249+58744*(degree j*(degree j+1)))+
    58744*((2*j)*(j+2))+2*probeTime j+200+inspectTime j

theorem separate (r : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :
    allowance r hs j=overhead r hs j+slope r hs*(baseCost (j^4))^2 := by
  simp only [allowance,price,Mixed.Forest.unitPrice,Mixed.eraseAllowance,Rates.eraseBudget,
    Rates.pruneBudget,Rates.budget,ite_true,overhead,slope,baseCost]
  ring

open Mixed.Capped (linear const degree_le)

theorem overhead_bound (r : Rates) (hs : Merger.Spec ops rep φ C) :
    Capped (overhead r hs) 5 := by
  have inc := linear.add (const 1)
  have path := (const 58744).mul (degree_le.mul (degree_le.add (const 1)))
  have loop := (const 58744).mul (((const 2).mul linear).mul (linear.add (const 2)))
  have primary : Capped primaryTime 1 :=
    (((const Epoch.Registry.rate).mul inc).add ((const 504).mul linear)).add (const 3240)
  have scan : Capped probeTime 1 :=
    ((const TicketTree.Flags.budget).mul inc).add (const 4)
  have check : Capped inspectTime 1 :=
    (((const TicketTree.issueRate).mul inc).add ((const 8).mul linear)).add (const 57)
  have small := (const (r.scale*Tagged.factor hs baseHeap.toVerticalHeap)).mul inc
  have covered := ((((Capped.removal.add small).add primary).add ((const 5212).mul linear)).add
    (const 249)).add path
  exact ((((((const (r.insertBudget hs)).mul inc).add covered).add loop).add
      ((const 2).mul scan)).add (const 200)).add check

theorem delete_bound (r : Rates) (hs : Merger.Spec ops rep φ C) :
    ∃c,∀j,256≤j → allowance r hs j≤c*((baseCost (j^4))^2+j) := by
  obtain ⟨c,h⟩ := overhead_bound r hs
  refine ⟨c+slope r hs,?_⟩
  intro j big
  have pos : 1≤logBudget (j^4) := Nat.le_add_right ..
  have small : j^5≤(baseCost (j^4))^2 := by
    unfold baseCost
    rw [Nat.mul_pow,←pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 5≤4*2)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rw [separate,Nat.add_mul]
  exact Nat.add_le_add ((h j big).trans (Nat.mul_le_mul_left _ (small.trans (Nat.le_add_right ..))))
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

theorem ninth (r : Rates) (hs : Merger.Spec ops rep φ C) :
    ∃c,∀j,256≤j → allowance r hs j≤c*j^9 := by
  obtain ⟨c,h⟩ := delete_bound r hs
  obtain ⟨k,le⟩ := logBudget_pow_le_linear 2
  refine ⟨c*(72*k+1),?_⟩
  intro j big
  rw [Nat.mul_assoc]
  apply (h j big).trans
  apply Nat.mul_le_mul_left
  have len : logBudget (j^4)≤6*logBudget j := by
    have low : 1≤logBudget j := Nat.le_add_right ..
    have high := logBudget_power j 4
    omega
  have square : logBudget (j^4)^2≤72*k*j := by
    refine (Nat.pow_le_pow_left len 2).trans ?_
    nlinarith [Nat.mul_le_mul_left k (show 1≤j by omega),le j]
  have linear_ : j≤j^9 := by
    simpa using Nat.pow_le_pow_right (by omega : 0<j) (by decide : 1≤9)
  unfold baseCost
  nlinarith only [linear_,Nat.mul_le_mul_left (j^8) square]

theorem tariff_bound (r : Rates) (hs : Merger.Spec ops rep φ C) :
    ∃c,∀j,256≤j → ∀d,tariff r hs j d≤c*(if d then j^9 else j) := by
  obtain ⟨x,insert_⟩ := insertPrice_linear r hs
  obtain ⟨y,delete_⟩ := ninth r hs
  refine ⟨2*x+y,?_⟩
  intro j big d
  cases d
  · change insertPrice r hs j≤(2*x+y)*j
    apply (insert_ j).trans
    nlinarith [Nat.mul_le_mul_left x (show 1≤j by omega)]
  exact (delete_ j big).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
