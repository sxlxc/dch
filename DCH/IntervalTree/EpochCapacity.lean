module

public import DCH.IntervalTree.Terminal
public import DCH.Kinetic.Parameters
import Mathlib.Tactic

/-! Exact bounds for a fixed-capacity interval-tree epoch starting at
2^j insertions. The secondary history fits in j^4, even for discontinuous
monotone deletion budgets. -/

@[expose] public section
namespace DCH.IntervalTree
open Kinetic BTree Snapshot

def chunkSize (j : ℕ) := 1+(j+1)/degreeLog j

theorem epoch_parameters {j : ℕ} (hj : 256 ≤ j) :
    2 ≤ degree j ∧ 8*degree j ≤ j ∧ 0 < chunkSize j ∧
      chunkSize j ≤ j ∧ 8*blockCap j*(2*degree j)*(2*chunkSize j) ≤ j^4 := by
  let l := Nat.log 2 j
  have hl : 8 ≤ l := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have he : degreeLog j + 3 = l := by dsimp [degreeLog,l]; omega
  have hd : degreeLog j ≥ 5 := by omega
  have hbase : 2 ≤ degree j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ degreeLog j by omega)
  have hdeg : degree j * 8 ≤ j := by
    change 2^degreeLog j * 2^3 ≤ j
    rw [←pow_add,he]
    exact Nat.pow_log_le_self _ (by omega)
  have hdiv := Nat.div_mul_le_self (j+1) (degreeLog j)
  have hsmall : chunkSize j ≤ j := by
    unfold chunkSize
    nlinarith [Nat.mul_le_mul_left ((j+1)/degreeLog j) hd]
  have hcap := (epoch_blocks (n := 0) hj (Nat.zero_le _)).2.2
  have hb : blockCap j * 8 ≤ j^2 :=
    (Nat.mul_le_mul_left (blockCap j) (show 8 ≤ Nat.log 2 j+1 by omega)).trans hcap
  refine ⟨hbase,by simpa [Nat.mul_comm] using hdeg, Nat.add_pos_left (by decide : 0 < 1) _,hsmall,?_⟩
  have prod := Nat.mul_le_mul (Nat.mul_le_mul hb hdeg) hsmall
  nlinarith

theorem epoch_secondary_history {j n : ℕ} (hj : 256 ≤ j) (hn : n ≤ 2^(j+1))
    (t : Root ℝ (degree j)) (ord : t.keys.Pairwise (· < ·))
    (bs : Finset (Finset Point)) (blocks : bs.card ≤ (Blocks.schedule (degree j) n).sum)
    (u : NodeName)
    (installed : ∀ B ∈ bs, ∀ c ∈ blockChunks B (chunkSize j), ∀ x, endsAt c x → x ∈ t.keys)
    (S : Finset Point) (actual canonical : Owners NodeName)
    (origin : ∀ p ∈ settled S actual canonical u, ∃ B ∈ bs,
      ∃ c ∈ assigned (epoch_parameters hj).1 t B (chunkSize j) u, p ∈ c.lines)
    (half : (occupants S actual u).card ≤ 2*(settled S actual canonical u).card)
    (count : ℕ) (history : count ≤ 2*(occupants S actual u).card) :
    count ≤ j^4 := by
  obtain ⟨deg,_,pos,_,exactCap⟩ := epoch_parameters hj
  apply (all_secondary_capacity deg t ord bs _ pos u installed S actual canonical origin half count history).trans
  apply le_trans _ exactCap
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (blocks.trans (epoch_blocks hj hn).1)))

end DCH.IntervalTree
