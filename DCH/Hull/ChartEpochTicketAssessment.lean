module

public import DCH.Hull.ChartEpochTicketInvoice
import Mathlib.Tactic

/-! Bound the whole physical allowance by the secondary bill for the same reports, retirements and failed moves. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Buckets (Config)
open Buckets.Stream (inserted schedule removed)
open Maintenance Perturb Filter
open Sentinels.Symbolic (Report editReal retired powers)
namespace Terminal

variable {c : Config} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}
  {v : ℝ → Point → Point} {getId : ℝ → Point → ℕ}

local notation "base" => baseHeap.toVerticalHeap

open Lifted
variable {U : Type} {F : ℕ→ℕ} {I : Instance U F}
  {s₀ : Dynamic hs I base c.point c.tag c.exponent}
  {ps : List Point} {del w elapsed prim : ℕ} {events : List SecondaryCall}


private theorem multiply {u a b : ℕ} (n : ℕ) (h : a≤u*b) :
    n*a≤u*(n*b) := by rw [mul_left_comm u]; exact Nat.mul_le_mul_left n h

private theorem combine {u p q r a b d : ℕ} (high : 1≤u)
    (one : p≤u*a) (two : q≤u*b) (three : r≤u*d) :
    p+q+r+6≤u*(a+b+6+d) := by
  simp only [Nat.mul_add]; omega

theorem item_bound (M : ℕ) (big : 256≤c.exponent) (idx : Buckets.Epoch)
    (v : Point→Point) (names : Point→ℕ) (η : ℝ) (cmd : SCall) :
    item M c idx cmd≤surcharge M*SecondaryCall.fee base names c.exponent
      (cmd.real v c.tag η) (forcedCount c idx cmd) := by
  have pos : 1≤surcharge M := by unfold surcharge; omega
  cases cmd with
  | publish ids rs =>
    simp only [Sentinels.Symbolic.Call.real,SecondaryCall.fee,SecondaryCall.chunks,
      SecondaryCall.volume,SecondaryCall.erased,List.length_map,born_length,
      Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    exact combine pos (multiply rs.length (report_bound M c.exponent))
      (multiply (ids.length+Buckets.Stream.count rs) (line_bound (j:=c.exponent) M))
      (multiply (trials c idx ids rs).length (penalty_bound M c.exponent))
  | erase i =>
    have pay := erase_bound (n:=c.exponent^4) (by exact Nat.one_le_pow _ _ (by omega))
    refine pay.trans (Nat.mul_le_mul (by unfold surcharge; omega) ?_)
    simp only [Sentinels.Symbolic.Call.real,SecondaryCall.fee,SecondaryCall.chunks,forcedCount,
      SecondaryCall.volume,SecondaryCall.erased,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
    apply le_trans _ (Nat.le_add_left ..)
    exact Nat.le_mul_of_pos_left _ (by change 0<24*(1100+1);decide)

theorem invoice_bound (M : ℕ) (big : 256≤c.exponent) (idx : Buckets.Epoch)
    (v : Point→Point) (names : Point→ℕ) (η : ℝ) (cs : List SCall) :
    invoice M c idx cs≤surcharge M*SecondaryCall.bill base names c.exponent
      (cs.map (Sentinels.Symbolic.Call.real v c.tag η)) (transfers c idx cs) := by
  induction cs generalizing idx with
  | nil => exact Nat.zero_le _
  | cons cmd cs ih =>
    rw [invoice,List.map_cons,transfers,SecondaryCall.bill_cons,Nat.mul_add]
    exact Nat.add_le_add (item_bound M big idx v names η cmd) (ih _)

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
