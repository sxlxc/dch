module

public import DCH.Splitter.ProbePhysical
public import DCH.Splitter.ProbeSaved
import Mathlib.Tactic

/-! Relate the final rank to the number of recorded rounds already spent. This permits incremental funding of tie resolution through suspended searches with zero extra potential on a fresh splitter. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

variable {i k : ℕ} {s : Cursor}

theorem near_hit (h : Near n k s) (found : step c.inspect s=.found i) :
    min i (n+1-i) ≤ 2^(k+1)+1 := by
  have pair (j : ℕ) (low : j≤2^(k+1) ∨ n≤j+2^(k+1)) (ok : probe c.inspect j=.found i) :
      min i (n+1-i) ≤ 2^(k+1)+1 := by
    have pos : 0<2^(k+1) := by positivity
    unfold probe at ok
    dsimp only at ok
    split_ifs at ok <;> cases ok <;> omega
  cases s with
  | narrow =>
    rw [Near] at h
    rw [step] at found
    split at found <;> rename_i e <;> first | contradiction | cases found;exact pair _ (by rw [pow_succ];omega) e
  | grow =>
    rw [Near] at h
    rw [step] at found
    split at found
    · rename_i e;cases found;exact pair _ (by rw [pow_succ];omega) e
    · contradiction
    · contradiction
    dsimp only at found
    split at found <;> rename_i e <;> first | contradiction | cases found;exact pair _ (by rw [pow_succ];omega) e

theorem rank_limit {st : State c} (held : ValidHistory st) (hm : c.Shrinks d)
    (f : Oracle d) {hit : d.Uncolored i}
    (obs : ((st.shrink hm).query f).reply=.split i hit) :
    let count := ((st.shrink hm).query f).rounds
    0<count ∧ SplitterTree.limit n i ≤ st.moves+count+2 := by
  have route := path (st.shrink hm) f
  rw [obs,EndsAt,shrink] at route
  obtain ⟨end_,j,trail,done_,fee⟩ := route
  have close := near_hit (held.2.1.near.advance trail) done_
  have large : min i (n+1-i)<2^(st.moves+j+3) := by
    rw [show st.moves+j+3=st.moves+j+1+2 by omega,pow_add]
    have pos : 0<2^(st.moves+j+1) := by positivity
    norm_num
    omega
  have ne : min i (n+1-i)≠0 := by have := hit.real;omega
  have bound : (min i (n+1-i)).log2<st.moves+j+3 :=
    lt_of_not_ge fun ge => large.not_ge ((Nat.le_log2 ne).mp ge)
  dsimp only [SplitterTree.limit]
  omega

end Replay
end DCH.OracleArray.ProbeTree
