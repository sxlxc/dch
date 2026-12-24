module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFixedRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open DCH.Merger DisjointCoreBack

namespace Block.Opened
variable {I J : Inputs} {xs : List Point}

def pairCost (f : Bool → ℕ) := f false + f true
private theorem fits (f : Bool → ℕ) (d : Bool) : f d ≤ pairCost f := by
  cases d
  · exact Nat.le_add_right ..
  exact Nat.le_add_left ..

/-- A single constant covers either side and all four boundary outcomes. -/
def fixedCost := pairCost fun b => pairCost fun l => pairCost fun r => overhead b l r

theorem funded (b l r : Bool) : overhead b l r ≤ fixedCost :=
  (fits (overhead b l) r).trans ((fits (fun i => pairCost (overhead b i)) l).trans
    (fits (fun j => pairCost fun i => pairCost (overhead j i)) b))

private theorem pay {n i j k m a c d u : ℕ} (enough : m ≤ c) (positive : 1 ≤ u) :
    i+1+(j+1+(k+1+(d+(n+m)))) ≤
      0+(i+1+(j+1+(k+1+n)))+ceiling (a+d+c+addSpace)*u := by
  have fixed : d+m ≤ ceiling (a+d+c+addSpace) := by
    unfold ceiling secondSpace
    omega
  have step := Nat.mul_le_mul_left (ceiling (a+d+c+addSpace)) positive
  rw [Nat.mul_one] at step
  omega

theorem payment (i j k n : ℕ) (b l r : Bool) :
    i+1+(j+1+(k+1+(dispatchFee+(n+overhead b l r)))) ≤
      0+(i+1+(j+1+(k+1+n)))+ceiling (Before.caseSize Room fixedCost)*units I J xs :=
  pay (funded b l r) (by unfold units;omega)

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
