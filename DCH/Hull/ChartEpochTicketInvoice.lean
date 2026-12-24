module

public import DCH.Hull.ChartEpochTicketShadow
public import DCH.Hull.ChartEpochTicketReserve
import Mathlib.Tactic

/-! Total supplemental charges of a physical queue. Each term uses the actual intermediate state before the corresponding command. -/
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


def visits : SCall → ℕ
  | .publish ids rs => ids.length+Buckets.Stream.count rs
  | .erase _ => 0

def item (M : ℕ) (c : Config) (idx : Buckets.Epoch) : SCall → ℕ
  | .publish ids rs => Buckets.Renew.allowance M c idx ids c.tag rs
  | .erase _ => charge c.exponent

def invoice (M : ℕ) (c : Config) : Buckets.Epoch → List SCall → ℕ
  | _,[] => 0
  | idx,cmd::cs => item M c idx cmd+invoice M c (advance c idx cmd) cs

def surcharge (M : ℕ) :=
  (2*M+27)+92+(6*Buckets.Write.ordinary M+58)+Buckets.Write.deletion+
    (2*DCH.Incremental.ResidentBase.deleteRate+23)+6

theorem erase_bound {n : ℕ} (pos : 1≤n) :
    SecondaryHeader.epochPrice true n≤(2*DCH.Incremental.ResidentBase.deleteRate+23)*(n*logBudget n+1) := by
  let x := DCH.Incremental.ResidentBase.deleteRate
  have ln : 1≤logBudget n := Nat.le_add_right 1 _
  have d := Nat.mul_le_mul_right (logBudget n)
    (Nat.mul_le_mul_left x (show 1+n≤2*n by omega))
  have z := Nat.mul_le_mul_left n ln
  change x*(1+n)*logBudget n+(3*n+20)≤(2*x+23)*(n*logBudget n+1)
  nlinarith only [d,z,Nat.zero_le x]

theorem report_bound (M j : ℕ) :
    (2*M+27)*(20*j+1)+92≤surcharge M*(20*j+9) := by
  let a := 2*M+27
  have h : a+92≤surcharge M := by unfold surcharge; dsimp [a]; omega
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  change a*(20*j+1)+92≤_
  nlinarith only [Nat.zero_le a,Nat.zero_le j]

theorem line_bound {j : ℕ} (M : ℕ) :
    (6*Buckets.Write.ordinary M+58)*logBudget j≤
      surcharge M*(6*BucketMemory.rate base (2*j^4)+60) := by
  have pow : j≤j^4 := Nat.le_self_pow (by decide) _
  have small := Rebuild.logBudget_mono (pow.trans (show j^4≤2*j^4 by omega))
  have norm : logBudget (2*j^4)≤BucketMemory.rate base (2*j^4) := by
    unfold BucketMemory.rate
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  exact Nat.mul_le_mul (show _≤surcharge M by unfold surcharge; omega)
    ((small.trans norm).trans (by omega))

theorem penalty_bound (M j : ℕ) :
    Buckets.Write.deletion*(j^4*logBudget (j^4))≤
      surcharge M*(baseHeap.factor*(j^4*logBudget (j^4)+1)) :=
  Nat.mul_le_mul (by unfold surcharge; omega)
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by change 0<24*(1100+1);decide)))

theorem born_length (r : List Report) (v : Point→Point) (tag names : Point→ℕ) (η : ℝ) :
    (reportHandles names (r.map (Report.real v tag η))).length=Buckets.Stream.count r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    unfold reportHandles Buckets.Stream.count at *
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_map,ih]
    exact congrArg (·+_) (List.length_map ..)

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
