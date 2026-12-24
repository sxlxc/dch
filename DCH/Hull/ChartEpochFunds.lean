module

public import DCH.Hull.ChartEpochStages
import Mathlib.Tactic

/-! A separate credit reserve at each historical level pays for
rebuilding the physical representation. Its deposit is logarithmic.
The reserve is empty in the initial state and on entry to a new level. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Kinetic
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ} {U : EpochUpdates S E}
  {hp : Parametric.Heap U.Store logBudget} {X : Index hp} {A : View S}
  {P : Stages S K}

namespace Agreement

theorem linked (same : Agreement U A X) (a : U.Store) (B : Finset Point)
    (n cr : ℕ) (m : Store (K+2) 6) :
    Linked X (P.engine U) a B n cr m ↔ Boundary.Clock m.extra a.history a.exponent ∧
      ∃ x, Ready A P a.data x m.base ∧ cr=x+P.bank a.exponent a.history := by
  constructor
  · rintro ⟨⟨old,x,state,cost⟩,closed,query⟩
    exact ⟨old,x,⟨state,closed,(same.query ..).mp query⟩,cost⟩
  · rintro ⟨old,x,⟨state,closed,query⟩,cost⟩
    exact ⟨⟨old,x,state,cost⟩,closed,(same.query ..).mpr query⟩

end Agreement

namespace Stages
variable (P : Stages S K)

theorem room_bound (hp : Parametric.Heap U.Store logBudget) (a : U.Store) :
    P.room a.exponent≤(P.engine U).peak hp a a.history := by
  have space : 2^a.exponent≤2^256+a.history := by rw [a.level];exact epochIndex_space _
  change P.cells*(1+2^(a.exponent+1))≤P.cells*(3+2^256*2)*(1+a.history+hp.space a)
  rw [Nat.mul_assoc,pow_succ]
  apply Nat.mul_le_mul_left
  have linear : 1+2^a.exponent*2≤3+2^256*2+3*a.history := by omega
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  exact linear.trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _).trans (Nat.le_add_right ..))

theorem released {j n y y' work fee : ℕ} (large : 256≤j) (edge : n=2^(j+1))
    (cost : work+y'≤y+P.multiplier*fee+P.load*loadSize j) :
    work+(y'+P.bank (j+1) n)≤y+P.multiplier*fee+P.bank j n := by
  obtain ⟨pay,empty⟩ := growth_release large edge
  have fit : loadSize j≤8*growthBank j n := by rw [edge] at pay ⊢;exact pay
  unfold bank
  simp only [empty,Nat.mul_zero,Nat.add_zero]
  exact cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ fit) _)

theorem funds {j n work cr x y k fee₁ fee₂ actual : ℕ}
    (level : j=epochIndex n)
    (first : work+x≤cr+P.multiplier*fee₁+P.slack*(j+1))
    (second : k+y≤x+P.multiplier*fee₂+P.bank j (n+1))
    (fees : fee₁+fee₂≤actual) :
    work+12+k+y ≤ cr+P.bank j n+P.multiplier*actual+((P.slack+P.load*8)*257+12)*logBudget n := by
  have deposit := Nat.mul_le_mul_left (P.load*8) (growth_deposit j n)
  have fit : j+1≤257*logBudget n := by rw [level];exact epochIndex_log _
  have price := Nat.mul_le_mul_left (P.slack+P.load*8) fit
  have pay := Nat.mul_le_mul_left P.multiplier fees
  have pos : 1≤logBudget n := Nat.le_add_right 1 _
  simp only [bank,Nat.add_mul,Nat.mul_add,←Nat.mul_assoc] at deposit first second price pay ⊢
  omega

theorem erase_funds {j n work cr x fee actual : ℕ}
    (level : j=epochIndex n)
    (step : work+x≤cr+P.multiplier*fee+P.slack*(j+1))
    (fees : fee≤actual) :
    work+(x+P.bank j n) ≤ cr+P.bank j n+P.multiplier*actual+((P.slack+P.load*8)*257+12)*logBudget n := by
  have fit : j+1≤257*logBudget n := by rw [level];exact epochIndex_log _
  have price := Nat.mul_le_mul_left P.slack fit
  have pay := Nat.mul_le_mul_left P.multiplier fees
  rw [←Nat.mul_assoc] at price
  simp only [Nat.add_mul]
  omega

end Stages
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
