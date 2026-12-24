module
public import DCH.Unified.Merger.SpineBack.Fees
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open DCH.Merger DisjointCore DisjointCoreBack MergerReplace MergerCharges
open DCH.Merger.Physical.BridgeCode (PreservesSelections)
open SpineBack (SpineFees localRate)

def consumedBudget : ℕ := 4096 * (unitPrice + rate_sp * treeRate)

/-- The fixed and per-origin allowances after reserving refresh and back work. -/
def fixedSlack (scale locality : ℕ) : ℕ :=
  basePrice - (localRate scale * (1+locality) + backRate * (2+locality))

def consumedSlack (scale multiplicity : ℕ) : ℕ :=
  consumedBudget - ((localRate scale + backRate) * multiplicity)

def spineFees_of_components {I J : Inputs} {L : List Point} {x y : Data}
    {frontWork phaseWork localUnits scale cFront cPhase cPer cap base per locality multiplicity : ℕ}
    {A B : Finset Point} {ops : List (ℕ × ℕ)}
    (keep : PreservesSelections I J x.selected y.selected)
    (left : consumedOrigins I J L x.selected y.selected false A)
    (right : consumedOrigins I J L x.selected y.selected true B)
    (trace : TreeBill.Trace x.reserve y.reserve ops) (fee : ∀ op ∈ ops, op.2 ≤ cap)
    (calls : ops.length ≤ base * units I J L + per * (A.card+B.card))
    (front : frontWork ≤ cFront * units I J L)
    (phase : phaseWork ≤ (ops.map Prod.fst).sum + cPhase * units I J L + cPer * (A.card+B.card))
    (cover : localUnits ≤ locality * units I J L + multiplicity * (A.card+B.card))
    (fixed : cFront + cPhase + localRate scale * (1+locality) + backRate * (2+locality) +
      cap * base ≤ basePrice)
    (variableCost : cPer + localRate scale * multiplicity + backRate * multiplicity +
      cap * per ≤ consumedBudget) : SpineFees I J L x y frontWork phaseWork localUnits scale where
  A := A
  B := B
  keep := keep
  left := left
  right := right
  ops := ops
  trace := trace
  cap := cap
  fee := fee
  base := base
  per := per
  calls := calls
  prior := cFront + cPhase
  priorPer := cPer
  other := by rw [Nat.add_mul]; omega
  locality := locality
  multiplicity := multiplicity
  cover := cover
  packet := by omega
  room := by
    change _ ≤ consumedBudget
    omega
  fixed := fixed
  variableCost := variableCost

theorem fee_slack {scale locality multiplicity fixed per : ℕ}
    (fixedReserve : localRate scale * (1+locality) + backRate * (2+locality) ≤ basePrice)
    (consumedReserve : (localRate scale + backRate) * multiplicity ≤ consumedBudget) :
    (fixed + localRate scale * (1+locality) + backRate * (2+locality) ≤ basePrice ↔
      fixed ≤ fixedSlack scale locality) ∧
    (per + localRate scale * multiplicity + backRate * multiplicity ≤ consumedBudget ↔
      per ≤ consumedSlack scale multiplicity) := by
  rw [Nat.add_mul] at consumedReserve
  unfold fixedSlack consumedSlack
  rw [Nat.add_mul]
  omega

theorem spineFees_of_budget {I J : Inputs} {L : List Point} {x y : Data}
    {frontWork phaseWork localUnits scale cFront cPhase cPer cap base per locality multiplicity : ℕ}
    {A B : Finset Point} {ops : List (ℕ × ℕ)}
    (keep : PreservesSelections I J x.selected y.selected)
    (left : consumedOrigins I J L x.selected y.selected false A)
    (right : consumedOrigins I J L x.selected y.selected true B)
    (trace : TreeBill.Trace x.reserve y.reserve ops) (fee : ∀ op ∈ ops, op.2 ≤ cap)
    (calls : ops.length ≤ base * units I J L + per * (A.card+B.card))
    (front : frontWork ≤ cFront * units I J L)
    (phase : phaseWork ≤ (ops.map Prod.fst).sum + cPhase * units I J L + cPer * (A.card+B.card))
    (cover : localUnits ≤ locality * units I J L + multiplicity * (A.card+B.card))
    (fixedReserve : localRate scale * (1+locality) + backRate * (2+locality) ≤ basePrice)
    (consumedReserve : (localRate scale + backRate) * multiplicity ≤ consumedBudget)
    (fixed : cFront + cPhase + cap * base ≤ fixedSlack scale locality)
    (perOrigin : cPer + cap * per ≤ consumedSlack scale multiplicity) :
    Nonempty (SpineFees I J L x y frontWork phaseWork localUnits scale) := by
  have slack := fee_slack (fixed:=cFront+cPhase+cap*base) (per:=cPer+cap*per) fixedReserve consumedReserve
  have hfixed := slack.1.mpr fixed
  have hper := slack.2.mpr perOrigin
  exact ⟨spineFees_of_components keep left right trace fee calls front phase cover (by omega) (by omega)⟩

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
