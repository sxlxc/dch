module

public import DCH.Merger.ReestablishPublicationWork
public import DCH.Merger.ReestablishEditedPotential

/-! Use a single certificate potential for edits to either input. A
directional pass weights the stationary input by seven. Charging the
other six copies of the edited chain's credit costs only fresh vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set
open scoped Classical

def archivePotential (S T oldSel newSel : Finset Point) (forwardEnergy reverseEnergy csp : ℕ) :=
  forwardEnergy + reverseEnergy + 7 * certificatePotential S T oldSel newSel csp

theorem archivePotential_swap (S T a b : Finset Point) (x y csp : ℕ) :
    archivePotential S T a b x y csp=archivePotential T S b a y x csp := by
  unfold archivePotential certificatePotential
  ac_rfl

private theorem scale_payment {n m phase before after prevFixed newFixed prevEdited newEdited limit entryWork fee growth a b}
    (settle : PublicationBudget n m phase (after+7*newFixed+newEdited) limit)
    (charge : entryWork+limit≤before+7*prevFixed+prevEdited+fee)
    (topUp : newEdited≤prevEdited+growth) :
    entryWork+phase+a*n+b*m+(b+1)*(after+7*(newFixed+newEdited)) ≤
      (b+1)*(before+7*(prevFixed+prevEdited))+(b+1)*(fee+6*growth)+26*a+170*b := by
  let k := b+1
  have phaseCost := settle.withRows a b
  have scaled := Nat.mul_le_mul_left k charge
  have copies := Nat.mul_le_mul_left (k*6) topUp
  have pre : entryWork≤k*entryWork := by dsimp [k];rw [Nat.add_mul,Nat.one_mul];omega
  change _+k*(after+7*(newFixed+newEdited))≤k*(before+7*(prevFixed+prevEdited))+k*(fee+6*growth)+26*a+170*b
  change _+k*(after+7*newFixed+newEdited)≤k*limit+26*a+170*b at phaseCost
  simp only [Nat.mul_add,Nat.mul_assoc] at scaled copies phaseCost ⊢
  have split (x : ℕ) : k*(7*x)=k*x+k*(6*x) := by ring
  rw [split newEdited,split prevEdited]
  omega

/-- Uniform bound for both phase passes and publication of their changed
site windows. The caller can insert the measured costs of reading the
old rows and publishing new rows. -/
theorem PublicationBudget.balanced {S V T left left' right right' : Finset Point} {v : SpliceView}
    (edit : v.Valid V T) (shrinks : upperClosure T⊆upperClosure V)
    (survived : ∀u∈T,u∈right → u∈right') {e f e' f' csp n m phaseWork limit entryWork fee}
    (settle : PublicationBudget n m phaseWork
      (e'+f'+7*(∑z∈S,(phase S T left' z).credit csp)+(∑z∈T,(phase T S right' z).credit csp)) limit)
    (charge : entryWork+limit≤e+f+7*(∑z∈S,(phase S V left z).credit csp)+(∑z∈V,(phase V S right z).credit csp)+fee)
    (a b : ℕ) :
    entryWork+phaseWork+a*n+b*m+(b+1)*archivePotential S T left' right' e' f' csp ≤
      (b+1)*archivePotential S V left right e f csp+
        (b+1)*(fee+6*((csp+3)*v.fresh.length))+26*a+170*b := by
  have edited := settle_edited (S:=S) edit shrinks right right' ∅ csp (fun u m k _ => survived u m k)
  simp only [Finset.empty_inter,Finset.sum_empty,Nat.add_zero] at edited
  exact scale_payment settle charge edited

end DCH.Merger.Historical
