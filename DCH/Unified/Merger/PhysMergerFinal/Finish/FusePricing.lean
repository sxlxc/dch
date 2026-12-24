module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Redemption
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
variable {α β δ : ℕ} {I : Inputs} {K : Finset Point} {u : Name} {x : Data}

theorem energy_le (logic : BareLogical x I K u) : energy x ≤ 16 * volume I := by
  have small := List.length_filter_le (fun v : Loc => v.shortcut.isNone) x.all
  have count : (x.cuts false).length + (x.cuts true).length ≤ x.all.length := by
    rw [Data.all,List.length_append]
    exact Nat.add_le_add (logic.cuts false) (logic.cuts true)
  unfold energy
  have := logic.size
  omega

/-- Charge the shortcut scan for unmarked vertices and the active cut list.
The cap extends the price to arbitrary data at creation. -/
def rates (α β δ : ℕ) : Pricing :=
  let old := (Traversal.indexed α β).pricing
  ⟨fun I K x => old.balance I K x + δ * min (energy x) (16 * volume I),
    old.deposit + δ * 16, old.rate, by
      intro I legal x
      rw [Nat.add_mul,Nat.mul_assoc,←Nat.add_assoc]
      exact Nat.add_le_add (old.initial I legal x) (Nat.mul_le_mul_left _ (min_le_right ..))⟩

def indexed (α β δ : ℕ) : Invariant :=
  { Traversal.indexed α β with pricing := rates α β δ }

theorem balance (logic : BareLogical x I K u) :
    (indexed α β δ).pricing.balance I K x =
      (Traversal.indexed α β).pricing.balance I K x + δ * energy x := by
  simp only [indexed,rates,min_eq_left (energy_le logic)]

theorem invoice {z : Data} {J : Inputs} {G : Finset Point} {cap k n : ℕ}
    (logic : BareLogical x I K u)
    (bill : k + (Traversal.indexed α β).pricing.balance J G z ≤
      (Traversal.indexed α β).pricing.balance I K x + cap * n)
    (step : energy z ≤ energy x + n) :
    k + (indexed α β δ).pricing.balance J G z ≤
      (indexed α β δ).pricing.balance I K x + (cap + δ) * n := by
  rw [balance logic,Nat.add_mul]
  have left := Nat.mul_le_mul_left δ ((min_le_left (energy z) (16*volume J)).trans step)
  rw [Nat.mul_add δ] at left
  change k + ((Traversal.indexed α β).pricing.balance J G z + δ * min (energy z) (16*volume J)) ≤ _
  omega

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
