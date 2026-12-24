module

public import DCH.Splitter.ProbeHistory
import Mathlib.Tactic

/-! A depth-k deterministic replay uses only the two endpoint ranges of radius two to the k. The trace needed for a successful call is bounded by the eventual split rank. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

variable {s t : Cursor} {k : ℕ}

theorem ValidHistory.saved {st : State c} (held : ValidHistory st) (hm : c.Shrinks d)
    (f : Oracle d) {next : State d} {cov : ∀i,¬d.Uncolored i}
    (obs : ((st.shrink hm).query f).reply=.pause next cov) : ValidHistory next := by
  have h := path (st.shrink hm) f
  have fee := ((st.shrink hm).query f).account
  rw [obs,EndsAt,shrink] at h
  rw [obs] at fee
  simp only [State.shrink_moves] at fee
  obtain ⟨j,trail,last,total⟩ := h
  have old := held.2.1.stable held.1 cov hm
  exact ⟨cov,by rw [show next.moves=st.moves+j by omega];exact old.trans trail,last⟩

def Near (n k : ℕ) : Cursor → Prop
  | .grow lo hi z => lo≤2^k ∧ n≤hi+2^k ∧ z≤2^k
  | .narrow lo hi =>
    (lo≤2^k ∧ hi≤2^k) ∨ (n≤lo+2^k ∧ n≤hi+2^k)

theorem Near.change {read : Bits} (h : Near n k s) (move : step read s=.next t) :
    Near n (k+1) t := by
  have pos : 0<2^k := by positivity
  cases s with
  | narrow lo hi =>
    rw [Near] at h
    rw [step] at move
    split at move <;> first
      | contradiction
      | cases move;rw [Near,pow_succ];omega
  | grow lo hi z =>
    rw [Near] at h
    rw [step] at move
    split at move
    · contradiction
    · contradiction
    · cases move;rw [Near,pow_succ];omega
    dsimp only at move
    split at move <;> first
      | contradiction
      | cases move;rw [Near,pow_succ];omega

theorem Route.near {read : Bits} (p : Route read (start n) t k) : Near n k t := by
  induction p with
  | initial => simp [Near,start]
  | next _ go ih => exact ih.change go

theorem Near.advance {read : Bits} (h : Near n k s) (p : Route read s t j) :
    Near n (k+j) t := by
  induction p with
  | initial => exact h
  | next _ go ih => exact ih.change go

def Agrees (n width : ℕ) (real guess : Bits) :=
  ∀i,i≤width ∨ n≤ i+width → real i=guess i

theorem Near.compare {read guess : Bits} {width : ℕ} (h : Near n k s)
    (eq : Agrees n width read guess) (room : 2^(k+1)+1≤width) :
    step read s=step guess s := by
  have atPair (i : ℕ) (inside : i+1≤width ∨ n≤ i+width) :
      probe read i=probe guess i := by
    simp only [probe,eq i (by omega),eq (i+1) (by omega)]
  rw [pow_succ] at room
  cases s with
  | narrow lo hi =>
    rw [Near] at h
    rw [step,step,atPair _ (by omega)]
  | grow lo hi z =>
    rw [Near] at h
    rw [step,step,atPair (min hi (lo+z-1)) (by omega)]
    dsimp only
    rw [atPair (max (min hi (lo+z-1)+1) (hi+1-z)) (by omega)]

theorem Near.terminal (h : Near n k s) (stop : step c.inspect s=.pause) :
    c.beforeBlue.val≤2^(k+1) ∨ n≤c.redEnd.val+2^(k+1) := by
  have atPair (i : ℕ) (inside : i≤2^(k+1) ∨ n≤ i+2^(k+1))
      (seen : probe c.inspect i=.suspend) :
      c.beforeBlue.val≤2^(k+1) ∨ n≤c.redEnd.val+2^(k+1) := by
    simp only [probe,ProtectedColoring.inspect,Bool.and_eq_true,decide_eq_true_eq] at seen
    split_ifs at seen;omega
  cases s with
  | narrow =>
    rw [Near] at h
    rw [step] at stop
    split at stop <;> rename_i e <;> first | contradiction | exact atPair _ (by rw [pow_succ];omega) e
  | grow =>
    rw [Near] at h
    rw [step] at stop
    split at stop
    · contradiction
    · rename_i e;exact atPair _ (by rw [pow_succ];omega) e
    · contradiction
    dsimp only at stop
    split at stop <;> rename_i e <;> first | contradiction | exact atPair _ (by rw [pow_succ];omega) e

end Replay
end DCH.OracleArray.ProbeTree
