module

public import DCH.Kinetic.HistoryOps

/-! The kinetic bootstrap at the insertion-history interface. Its remaining
geometric implementation parameter is the primary Join--Delete block.
The secondary is exactly the supplied heap. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Rebuild

/-- Maximum of the secondary history caps used up through this insertion
count. The maximum is logical and is never computed by an operation. -/
def historyCap (n : ℕ) := (Finset.range (n+1)).sup (fun m => 2*blockCap (epochIndex m))

theorem cap_current (n : ℕ) : 2*blockCap (epochIndex n) ≤ historyCap n :=
  Finset.le_sup (f := fun m => 2*blockCap (epochIndex m)) (Finset.mem_range.mpr (Nat.lt_succ_self n))

theorem historyCap_mono : Monotone historyCap :=
  fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

def boostBudget (D : ℕ → ℕ) (n : ℕ) := logBudget n + D (historyCap n)

theorem boostBudget_mono {D : ℕ → ℕ} (mon : Monotone D) : Monotone (boostBudget D) :=
  fun _ _ h => Nat.add_le_add (logBudget_mono h) (mon (historyCap_mono h))

def HistoryHeap.space {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) :=
  epochStorage P s.phase.data.store.state + s.phase.data.index.size +
    2*s.phase.data.issued.length + 8

set_option exponentiation.threshold 400 in
theorem HistoryHeap.space_ok {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) :
    s.space ≤ 2^300*(A.factor+P.factor+1)*(s.phase.data.history+1) := by
  let n := s.phase.data.history
  let F := A.factor+P.factor+1
  have st := epoch_storage_bound P s.phase.data.store.state s.phase.valid.epoch s.large
  have room := (congrArg (fun j => (2:ℕ)^j) s.index_eq).le.trans (epochIndex_space n)
  have cap := s.phase.valid.bound
  have count : s.phase.data.localCount + 2^s.degreeIndex + 1 ≤ 2*n+2^256+1 := by omega
  have piece := Nat.mul_le_mul_left (2000*F) count
  have coeff : 4008+2000*(2^256+1) ≤ (2:ℕ)^300 := by norm_num
  have c1 := Nat.mul_le_mul_right F coeff
  have c2 := Nat.mul_le_mul_right n c1
  have fn := Nat.mul_le_mul_right n (show 1 ≤ F from Nat.le_add_left ..)
  have nn := s.phase.valid.size
  change s.phase.data.index.size ≤ n at nn
  unfold space; rw [s.phase.valid.length]
  change epochStorage P s.phase.data.store.state ≤ 2000*F*(s.phase.data.localCount+2^s.degreeIndex+1) at st
  change epochStorage P s.phase.data.store.state+s.phase.data.index.size+2*n+8 ≤ 2^300*F*(n+1)
  have one : 1 ≤ F := Nat.le_add_left ..
  nlinarith

theorem HistoryHeap.empty_ok {K H D} (P : Primary K) (A : Instance H D) (t : Option ℝ) :
    let s := HistoryHeap.empty P A t
    s.phase.live = ∅ ∧ s.clock = t ∧ s.phase.data.history = 0 ∧ s.credit = 0 := by
  refine ⟨rfl,by cases t <;> rfl,rfl,?_⟩
  have clear := (EpochState.empty_valid P A 256 (t.getD 0)).2
  change (EpochState.empty P A 256 (t.getD 0)).credit P+64000*(A.factor+P.factor+1)*growthBank 256 0+
    pendingBank (A.factor+P.factor+1) 0 t.isSome = 0
  simp [clear,growthBank,pendingBank,bank]

set_option exponentiation.threshold 400 in
/-- An unbounded-history implementation of Lemma 7, given its input heap
and costed primary block operations. The amortized estimates hold for each
successful return, with a common potential independent of the operation. -/
def bootstrap {K H D} (P : Primary K) (A : Instance H D) (mon : Monotone D) :
    Instance (HistoryHeap P A) (boostBudget D) where
  rep s S t n := s.phase.live = S ∧ s.clock = t ∧ s.phase.data.history = n
  empty := HistoryHeap.empty P A
  insert := HistoryHeap.add
  delete s := s.erase mon
  query := HistoryHeap.query
  potential := HistoryHeap.credit
  space := HistoryHeap.space
  factor := 2^300*(A.factor+P.factor+1)
  empty_rep t := ⟨(HistoryHeap.empty_ok P A t).1,(HistoryHeap.empty_ok P A t).2.1,(HistoryHeap.empty_ok P A t).2.2.1⟩
  empty_credit t := (HistoryHeap.empty_ok P A t).2.2.2
  space_bound := by rintro s _ _ _ ⟨_,_,rfl⟩; exact s.space_ok
  insert_ok := by
    rintro s _ _ _ ⟨rfl,rfl,rfl⟩ a fresh
    obtain ⟨ct,live,clk,cost⟩ := s.add_ok a fresh
    refine ⟨⟨live,clk,ct⟩,cost.trans (Nat.add_le_add_left ?_ _)⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num : 50000000 ≤ (2:ℕ)^300))
  delete_ok := by
    rintro s _ _ _ ⟨rfl,rfl,rfl⟩ a mem
    obtain ⟨ct,live,clk,cost⟩ := s.erase_ok mon a mem
    refine ⟨⟨live,clk,ct⟩,cost.trans (Nat.add_le_add_left ?_ _)⟩
    apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num : 150000 ≤ (2:ℕ)^300))
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    exact mon ((congrArg (fun j => 2*blockCap j) s.index_eq).le.trans (cap_current _))
  query_ok := by
    rintro s _ _ _ ⟨rfl,rfl,rfl⟩ u forward
    obtain ⟨ct,live,clk,minim,cost⟩ := s.query_ok u forward
    exact ⟨⟨live,clk,ct⟩,minim,cost⟩

end DCH.Kinetic
