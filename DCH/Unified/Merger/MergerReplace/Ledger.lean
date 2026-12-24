module

public import DCH.Unified.Merger.MergerReplace.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Ledger
open BridgeCode PaperReplace.Direct.Junction

/-- Each side can spend its own phase decrease once, including when the
same coordinate occurs in both sources. -/
def Charges (I J : Inputs) (L : List Point) (old new : Finset Point)
    (side : Bool) (D : Finset Point) :=
  ∀ q ∈ D, q ∉ L ∧ departureCredit I J side old new factor q

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L

private theorem sum_eq {K : Inputs} {U : Finset Point} {g : Bool}
    (sub : (K.side g).toFinset ⊆ U) (sel : Finset Point) :
    ∑ q ∈ U, ownerCredit K g sel factor q =
      ∑ q ∈ (K.side g).toFinset, ownerCredit K g sel factor q := by
  symm
  apply Finset.sum_subset sub
  intro q _ m
  simp [ownerCredit,phase,m,Phase.credit]

private theorem count {U D : Finset Point} (sub : D ⊆ U) (k : ℕ) :
    (∑ q ∈ U, if q ∈ D then k else 0) = D.card*k := by
  have eq : U.filter (· ∈ D) = D := by
    ext i
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun m => sub m))
  rw [← Finset.sum_filter,eq,Finset.sum_const,smul_eq_mul]

theorem pay_side (edit : LegalReplace I side p L) (keep : PreservesSelections I J old new)
    {g : Bool} {D : Finset Point} (charges : Charges I J L old new g D) :
    (∑ q ∈ ((J).side g).toFinset, ownerCredit J g new factor q) + D.card ≤
      (∑ q ∈ (I.side g).toFinset, ownerCredit I g old factor q) + L.length*40 := by
  let U := (I.side g).toFinset ∪ ((J).side g).toFinset ∪ (D ∪ L.toFinset)
  have x : (I.side g).toFinset ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have y : ((J).side g).toFinset ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have a : D ⊆ U := Finset.subset_union_left.trans Finset.subset_union_right
  have b : L.toFinset ⊆ U := Finset.subset_union_right.trans Finset.subset_union_right
  have point (q : Point) (_ : q ∈ U) :
      ownerCredit J g new factor q + (if q ∈ D then 1 else 0) ≤
        ownerCredit I g old factor q + (if q ∈ L.toFinset then 40 else 0) := by
    by_cases m : q ∈ D
    · obtain ⟨prior,fall⟩ := charges q m
      rw [ite_eq_left m,ite_eq_right (by simpa using prior : q ∉ L.toFinset),Nat.add_zero]
      exact fall
    rw [ite_eq_right m,Nat.add_zero]
    by_cases fresh : q ∈ L
    · rw [ite_eq_left (List.mem_toFinset.mpr fresh)]
      apply le_trans _ (Nat.le_add_left _ _)
      unfold ownerCredit
      cases phase ((J).side g).toFinset ((J).side (!g)).toFinset new q <;> simp [Phase.credit,factor]
    rw [ite_eq_right (by simpa using fresh : q ∉ L.toFinset),Nat.add_zero]
    exact retained_credit edit keep g factor fresh
  have all := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_eq y,sum_eq x,count a,count b,
    Nat.mul_one] at all
  exact all.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 40 (List.toFinset_card_le L)) _)

theorem pay (edit : LegalReplace I side p L) (keep : PreservesSelections I J old new)
    {A B : Finset Point} (left : Charges I J L old new false A)
    (right : Charges I J L old new true B) :
    credit J new factor + (A.card+B.card) + (I.report J).length ≤
      credit I old factor + 1 + 81*L.length := by
  have a := pay_side edit keep left
  have b := pay_side edit keep right
  have r := released edit
  change (∑ q ∈ ((J).side false).toFinset, ownerCredit J false new factor q) +
      (∑ q ∈ ((J).side true).toFinset, ownerCredit J true new factor q) +
        concealed J + _ + _ ≤
    (∑ q ∈ (I.side false).toFinset, ownerCredit I false old factor q) +
      (∑ q ∈ (I.side true).toFinset, ownerCredit I true old factor q) +
        concealed I + 1 + 81*L.length
  omega

end Ledger

end DCH.Unified.Merger.MergerReplace
