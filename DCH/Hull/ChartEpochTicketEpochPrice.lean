module

public import DCH.Hull.ChartEpochTicketAssessment
import Mathlib.Tactic

/-! Amortize the physical transfer and search allowances along the actual mixed history. This charge adds no startup term. -/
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


def extraRate (M : ℕ) := surcharge M*(2000000*(baseHeap.factor+1)+24)

private theorem simplify_price {u k n d j fee bill calls f : ℕ}
    (big : 256≤j) (small : d≤n) (count : calls≤2*(n+d))
    (bound : bill≤k*(n*j+d*f^2)+6*calls)
    (mult : fee≤u*bill) :
    fee≤u*(k+24)*(n*j+d*f^2) := by
  have h := Nat.mul_le_mul_left n (show 1≤j by omega)
  have step : bill≤(k+24)*(n*j+d*f^2) := by rw [Nat.add_mul]; omega
  rw [Nat.mul_assoc]
  exact mult.trans (Nat.mul_le_mul_left _ step)

set_option maxRecDepth 4096 in
theorem epoch_allowance (M : ℕ) (big : 256≤c.exponent)
    (history : SymbolicTrace s₀ idx ps del cs events w elapsed prim) :
    invoice M c (Sentinels.Symbolic.empty base) cs ≤
      extraRate M*(ps.length*c.exponent+del*(baseCost (c.exponent^4))^2) := by
  obtain ⟨η,e,b,t,p,actual,same⟩ := comparison_count (c:=c) history
  let f := pointEquiv e
  let v := lift (serialError c.tag) η
  let names := c.tag ∘ f.symm
  let calls := cs.map (Sentinels.Symbolic.Call.real v c.tag η)
  let fail := transfers c (Sentinels.Symbolic.empty base) cs
  let n := (ps.map f).length
  let j := c.exponent
  obtain ⟨vol,erased⟩ := actual.volume
  have size := vol.entries.1.counts.2.1
  have small : del≤n := by dsimp only [n,f];omega
  obtain ⟨charged,issues,_⟩ := actual.forced big (barrierCount j (baseCost (j^4)))
  rw [←same] at charged
  have bill := secondary_bill base names big calls n del fail small issues vol.linear erased charged
  have raw := invoice_bound M big (Sentinels.Symbolic.empty base) v names η cs
  have bound : calls.length≤2*(n+del) := (Nat.le_add_right ..).trans actual.call_count
  have out := simplify_price big small bound bill raw
  rw [show n=ps.length from List.length_map ..] at out
  exact out

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
