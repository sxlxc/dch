module

public import DCH.Kinetic.BootstrapBounds
public import DCH.Incremental.Credit
public import DCH.Kinetic.Base

/-! Two successive applications of Lemma 7 to the concrete insertion-only
upper hull give logarithmic historical update bounds. The primary block
used by both levels is the same Join--Delete implementation. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

def Instance.relax {H D E} (A : Instance H D) (C : ℕ) (bound : ∀ n, D n ≤ C*E n) : Instance H E where
  rep := A.rep
  empty := A.empty
  insert := A.insert
  delete := A.delete
  query := A.query
  potential := A.potential
  space := A.space
  factor := A.factor*(C+1)
  empty_rep := A.empty_rep
  empty_credit := A.empty_credit
  space_bound {s S t n} ok := (A.space_bound ok).trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos C)))
  insert_ok := by
    intro s S t n ok p fresh
    obtain ⟨v,cost⟩ := A.insert_ok ok p fresh
    exact ⟨v,cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos C))) _)⟩
  delete_ok := by
    intro s S t n ok p mem
    obtain ⟨v,cost⟩ := A.delete_ok ok p mem
    have up := Nat.mul_le_mul_left A.factor (bound n)
    exact ⟨v,by nlinarith [Nat.zero_le (A.factor*C),Nat.zero_le (A.factor*E n)]⟩
  query_ok := by
    intro s S t n ok u hu
    obtain ⟨v,m,cost⟩ := A.query_ok ok u hu
    exact ⟨v,m,cost.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos C)) _)⟩

abbrev insertionBase := DCH.Incremental.upperChain.baseHeap

theorem baseBudget_mono : Monotone (fun n => n*logBudget n) :=
  fun _ _ le => Nat.mul_le_mul le (Rebuild.logBudget_mono le)

def roundOne {K} (P : Primary K) := bootstrap P insertionBase baseBudget_mono

def roundTwo {K} (P : Primary K) := bootstrap P (roundOne P) (boostBudget_mono baseBudget_mono)

def historicalKineticHeap {K} (P : Primary K) :
    Instance (HistoryHeap P (roundOne P)) logBudget :=
  (roundTwo P).relax (Classical.choose second_boost_bound) (Classical.choose_spec second_boost_bound)

end DCH.Kinetic
