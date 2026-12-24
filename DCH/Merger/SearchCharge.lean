module

public import DCH.Splitter.ProtectedSlice
import Mathlib.Tactic

/-! Reserve enough of the split credit to resume a search between
two joined blocks. Each pair of permanent moves after the first four
releases one more unit. A pause still costs at most one unit. -/
@[expose] public section
namespace DCH.Merger
open OracleArray
variable {α : Type*}

def searchSpent : ℕ → ℕ
  | 0 => 0
  | j+1 => (j+1) + ((j+1)/2-2)

theorem searchSpent_eq (j : ℕ) : searchSpent j = j + (j/2-2) := by
  cases j <;> rfl

@[simp] theorem searchSpent_zero : searchSpent 0 = 0 := rfl

private theorem positive_rounds {n : ℕ} {c : ProtectedColoring n} (state : State c)
    (f : Oracle c) : 1 ≤ (state.query f).rounds := by
  rw [State.query]
  split <;> dsimp only <;> omega

theorem query_search_charge (s : Slice α) {old c : ProtectedColoring s.size}
    (state : State old) (shrink : old.Shrinks c) (test : α → Bool × Bool)
    (rep : s.Realizes test c) :
    let out := s.query state shrink test rep
    match out.1 with
    | .pause next _ => searchSpent state.moves + out.2 ≤ searchSpent next.moves+1
    | .cut i ok =>
      searchSpent state.moves + out.2 + (s.left i ok.real.2).credit +
        (s.right i ok.real.2).credit ≤ s.credit+10 := by
  let res := (state.shrink shrink).query (s.oracle test c rep)
  have h := res.account
  have asPair : s.query state shrink test rep =
      (match res.reply with | .split i ok => (Slice.Answer.cut i ok,res.rounds) | .pause t h => (.pause t h,res.rounds)) := rfl
  dsimp only
  rw [asPair]
  cases obs : res.reply with
  | pause t cov =>
    rw [obs] at h
    simp only [State.shrink_moves] at h
    have pos : 1 ≤ res.rounds := positive_rounds _ _
    change searchSpent state.moves+res.rounds ≤ searchSpent t.moves+1
    simp only [searchSpent_eq]
    omega
  | split i ok =>
    rw [obs] at h
    simp only [State.shrink_moves,SplitterTree.limit] at h
    let a := i
    let b := s.size+1-i
    have real := ok.real
    have sum : a+b=s.size+1 := by dsimp [a,b]; omega
    have one := SplitArray.split_credit a b
    rw [sum] at one
    have ext := FingerTree.sizeCredit_extend s.size
    unfold FingerTree.sizeCredit at ext
    change searchSpent state.moves+res.rounds+(s.left i real.2).credit+(s.right i real.2).credit ≤ s.credit+10
    have sizes : (s.left i real.2).size=a ∧ (s.right i real.2).size=b := by
      simp [Slice.left,Slice.right,a,b]; omega
    simp only [Slice.credit,sizes.1,sizes.2,searchSpent_eq]
    change state.moves+res.rounds ≤ 2*((min a b).log2+1)+2 at h
    omega

end DCH.Merger
