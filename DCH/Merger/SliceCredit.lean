module

public import DCH.Merger.SliceRows
public import DCH.Merger.SearchCharge
import Mathlib.Tactic

/-! A nonnegative potential for closed searches and trimmed array slices.
Saved search progress survives suspension. A successful split pays the
two fresh searches; deletion from an open extremity pays its own inspection. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open OracleArray
variable {α : Type*}

theorem state_moves_bound {n : ℕ} {c : ProtectedColoring n} (s : State c) : s.moves ≤ 2*n+3 := by
  have bound {lo hi k} (h : SplitterTree.bound (n := n) lo hi k) (a : lo≤hi) (b : hi≤n) : k ≤ n+1 := by
    have val := h lo le_rfl (by omega)
    have := Nat.log2_le_self (min lo (n+1-lo))
    unfold SplitterTree.limit at val
    omega
  cases s with
  | grow lo hi stride k ok pow l r =>
    have val := bound (State.depthBound ok.bounded pow l r) ok.ordered ok.bounded
    change k ≤ _; omega
  | narrow lo hi k d ok rem w lim =>
    have val := bound lim ok.ordered ok.bounded
    change 2*k+1-d ≤ _; omega

def sliceCredit (s : Slice α) := s.credit+4*s.size+4

def closedCredit (s : Slice α) {c : ProtectedColoring s.size} (st : State c) := sliceCredit s-searchSpent st.moves

theorem closedCredit_add (s : Slice α) {c : ProtectedColoring s.size} (st : State c) :
    closedCredit s st + searchSpent st.moves = sliceCredit s := by
  have := state_moves_bound st
  simp only [closedCredit,sliceCredit,searchSpent_eq]; omega

@[simp] theorem freshCredit (s : Slice α) : closedCredit s s.close=sliceCredit s := by rfl

theorem search_credit (s : Slice α) {old c : ProtectedColoring s.size} (st : State old) (hm : old.Shrinks c)
    (test : α → Bool × Bool) (bits : s.Realizes test c) :
    let out := s.query st hm test bits
    match out.1 with
    | .pause more _ => out.2 + closedCredit s more ≤ closedCredit s st + 1
    | .cut i free => out.2 + sliceCredit (s.left i free.real.2) + sliceCredit (s.right i free.real.2) ≤
        closedCredit s st + 18 := by
  have credit := query_search_charge s st hm test bits
  have previous := closedCredit_add s st
  let out := s.query st hm test bits
  change (match out.1 with | .pause more _ => _ | .cut i free => _) at credit ⊢
  cases obs : out.1 with
  | pause more cov =>
    rw [obs] at credit
    have saved := closedCredit_add s more
    dsimp only at credit ⊢; omega
  | cut i free =>
    rw [obs] at credit
    dsimp only at credit ⊢
    have limits := free.real
    have sizes : (s.left i limits.2).size+(s.right i limits.2).size=s.size+1 := by
      simp [Slice.left,Slice.right]; omega
    dsimp [sliceCredit] at previous ⊢
    omega

theorem trim_credit {S : Finset Point} (dir : TrimSide) (x : ℝ) (s : Slice (SiteInput S)) :
    let out := trimSlice dir x s
    out.2 + sliceCredit out.1 ≤ sliceCredit s+1 := by
  rw [trimSlice]
  split
  next ne =>
    split
    · dsimp only; omega
    · dsimp only
      have bound := trim_credit dir x (dir.shorten s ne)
      have smaller := dir.shorten_size s ne
      have del := SplitArray.delete_credit ne
      rw [show s.size-1=(dir.shorten s ne).size by omega] at del
      dsimp only [sliceCredit,Slice.credit] at bound ⊢
      omega
  next => dsimp only; omega
termination_by s.size
decreasing_by have := dir.shorten_size s (by assumption); omega

end DCH.Merger
