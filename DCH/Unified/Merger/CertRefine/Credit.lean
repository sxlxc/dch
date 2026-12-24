module

public import DCH.Unified.Merger.CertRefine.SymbolicHull
public import DCH.Merger.Machine.BridgeCreditLedger
public import DCH.Merger.ReportCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open DCH.Merger DCH.Merger.Physical.BridgeCode
open DCH.Merger.Physical.PaperReplace.Direct.Junction (concealed released)
open scoped Classical

/-- Charge exposed coordinates once, but maintain certificate credits per
occurrence, even when a coordinate belongs to both input chains. -/
def credit (I : Inputs) (sel : Finset Point) (c : ℕ) :=
  bridgePotential I sel c + concealed I

theorem credit_le (I : Inputs) (sel : Finset Point) (c : ℕ) :
    credit I sel c ≤ (I.left.length + I.right.length) * (c+4) := by
  have bound := (certificatePotential_le I.left.toFinset I.right.toFinset sel sel c).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
  unfold credit bridgePotential concealed
  rw [show c+4 = (c+3)+1 by omega,Nat.mul_succ]
  omega

private def weight (I : Inputs) (sel : Finset Point) (c : ℕ) (q : Point) :=
  ownerCredit I false sel c q + ownerCredit I true sel c q

private theorem total {I : Inputs} {D : Finset Point} (sub : I.points ⊆ D)
    (sel : Finset Point) (c : ℕ) :
    ∑ q ∈ D, weight I sel c q = bridgePotential I sel c := by
  have eq (g : Bool) : ∑ q ∈ D, ownerCredit I g sel c q =
      ∑ q ∈ (I.side g).toFinset, ownerCredit I g sel c q := by
    symm
    apply Finset.sum_subset
    · intro q m; exact sub (Tie.side_in (List.mem_toFinset.mp m))
    intro q _ out
    simp [ownerCredit,phase,out,Phase.credit]
  unfold weight
  rw [Finset.sum_add_distrib,eq false,eq true]; rfl

theorem replace_credit {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    {old new : Finset Point} (c : ℕ) (legal : I.Legal) (edit : LegalReplace I d p L)
    (keep : PreservesSelections I (I.replace d p L) old new) :
    let J := I.replace d p L
    credit J new c + (PerturbBridge.delta (PerturbBridge.hull I) (PerturbBridge.hull J)).length ≤
      credit I old c + 1 + (2 * (c+3) + 1) * L.length := by
  let J := I.replace d p L
  let D := I.points ∪ J.points ∪ L.toFinset
  have left : I.points ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have right : J.points ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have one (q : Point) (_ : q ∈ D) :
      weight J new c q ≤ weight I old c q + (if q ∈ L then 2*(c+3) else 0) := by
    by_cases m : q ∈ L
    · have cap (g : Bool) : ownerCredit J g new c q ≤ c+3 := by
        unfold ownerCredit
        cases phase (J.side g).toFinset (J.side (!g)).toFinset new q <;> simp [Phase.credit]
      rw [ite_eq_left m,weight]
      have a := cap false
      have b := cap true
      omega
    rw [ite_eq_right m,Nat.add_zero]
    exact Nat.add_le_add (retained_credit edit keep false c m) (retained_credit edit keep true c m)
  have bound := Finset.sum_le_sum one
  have filt : D.filter (fun q => q ∈ L) = L.toFinset := by ext; simp [D]; tauto
  rw [Finset.sum_add_distrib,total left,total right,← Finset.sum_filter,filt,Finset.sum_const,
    smul_eq_mul] at bound
  have ch := Nat.mul_le_mul_right (2*(c+3)) (List.toFinset_card_le L)
  have report := released edit
  dsimp only
  rw [PerturbBridge.hull_report legal edit,add_mul,one_mul,mul_comm (2*(c+3))]
  unfold credit
  unfold J at bound
  omega

end DCH.Unified.Merger.CertRefine
