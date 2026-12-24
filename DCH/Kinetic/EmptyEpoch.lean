module

public import DCH.Kinetic.HandleCredit

/-! Realize empty fixed-epoch caches, the free-slot list, and the current
kinetic time, and relate their allocated size to the historical epoch size. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild Cslib.Algorithms.Lean

def emptyLayer {K H D} (P : Primary K) (A : Instance H D) (t : ℝ) (h : ℕ) : Layer K A t h :=
  let store : Store A (some t) Secondary.empty := ⟨A.empty (some t),A.empty_rep _⟩
  ⟨[],routes h,Cache.filled P.empty h,⟨vacant h,vacant_valid h,Cache.filled none h,Secondary.empty,store⟩,Cache.filled none h⟩

def emptyDirectory (h : ℕ) : Directory h := ⟨fun _ => none,Cache.filled [] h,0⟩

theorem empty_layer_ok {K H D} (P : Primary K) (A : Instance H D) (t : ℝ) (h : ℕ) :
    (emptyLayer P A t h).OK P ∧ (emptyLayer P A t h).live P = ∅ ∧
      (emptyDirectory h).OK (fun r => P.lines ((emptyLayer P A t h).blocks.get r))
        (fun r => P.weight ((emptyLayer P A t h).blocks.get r)) := by
  refine ⟨?_,rfl,?_⟩
  · constructor
    · simpa [emptyLayer] using routes_nd h
    · intro i; simpa [emptyLayer] using route_mem i
    · exact .nil
    · simp [emptyLayer]
    · simp [emptyLayer]
    · intro i; simp only [emptyLayer,Cache.get_filled,P.empty_set]
      exact ⟨by simp,by simp⟩
    · simp [emptyLayer,endpoint]
    · rfl
    · exact Finset.empty_subset _
    · simp [emptyLayer,SlotCursor]
  · constructor <;> simp [emptyLayer,emptyDirectory,P.empty_set,P.empty_weight]

@[simp] theorem empty_credits {K H D} (P : Primary K) (A : Instance H D) (t : ℝ) (h p d B : ℕ) :
    handleCredit P (emptyLayer P A t h) p d B = 0 := by
  simp [emptyLayer,handleCredit,Layer.credit,rankData,mass,reserve,storeCredit,
    Secondary.empty,Secondary.potential,A.empty_credit]

theorem height_storage (B : ℕ) : 2^(Nat.clog 2 B) ≤ 2*B+1 := by
  by_cases two : 1 < B
  · have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) two
    change 2^(Nat.clog 2 B-1) < B at hp
    have pos := Nat.clog_pos (b := 2) (by decide) two
    have eq : Nat.clog 2 B = (Nat.clog 2 B-1)+1 := by omega
    calc
      _ = 2^((Nat.clog 2 B-1)+1) := congrArg (2^·) eq
      _ ≤ _ := by rw [pow_succ]; omega
  · interval_cases B <;> decide

theorem epoch_storage {j : ℕ} (large : 256 ≤ j) :
    2^(epochHeight j)*(epochHeight j+1) ≤ 12*j^3 ∧
      2^(epochHeight j)*(epochHeight j+1) ≤ 96*2^j := by
  let h := epochHeight j
  let B := blockCap j
  have z := (epoch_blocks (n := 0) large (Nat.zero_le _)).2.2
  have cap : B ≤ j^2 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans z
  have hsz : 2^h ≤ 2*B+1 := height_storage B
  have p := (epoch_scales large).2.1
  have bound : h+1 ≤ 4*j := by
    have l := Nat.log_le_self 2 j
    change h ≤ 4*(degreeLog j+1) at p
    unfold degreeLog at p; omega
  have cube : 2^h*(h+1) ≤ 12*j^3 := by
    have h₁ : 2^h ≤ 3*j^2 := by nlinarith
    nlinarith [Nat.mul_le_mul h₁ bound]
  have grow (n : ℕ) (hn : 8 ≤ n) : n^3 ≤ 8*2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ (a := 2)]
      have step : (n+1)^3 ≤ 2*n^3 := by nlinarith [Nat.mul_le_mul_right (n^2) hn,Nat.mul_le_mul_right n hn]
      omega
  exact ⟨cube,by nlinarith [grow j (by omega)]⟩

end DCH.Kinetic
