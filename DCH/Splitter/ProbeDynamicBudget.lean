module

public import DCH.Splitter.ProbeDynamicCount
import Mathlib.Tactic

/-! Cap a threshold search by the number of levels needed by the trial. The certificate allows truncation only once enough leaves have been inspected or skipped. Exactly one descending path can contribute to a nonterminal search. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

def follow (x : Result) (y : Unit → Result) : Result :=
  if x.done then skip x.index x.steps (y ()) else x

structure Seen (z : Result) (n len cap h work : ℕ) : Prop where
  small : z.index≤n
  done : z.done=true → z.index=len
  stop : z.done≠true → z.index=n ∧ n<len ∨ cap≤z.index
  work : z.steps≤work+(if z.done then 0 else h)

variable {x y : Result} {n m h' k j l r cap a b : ℕ}

theorem Seen.weaken (ok : Seen x n l a h k) (more : cap≤a) (price : k≤j)
    (height : h≤h') : Seen x n l cap h' j := by
  refine ⟨ok.small,ok.done,fun u => (ok.stop u).imp_right (more.trans ·),?_⟩
  have := ok.work
  split_ifs at * <;> omega

theorem outer_seen {next : Unit → Result}
    (one : Seen x (min n l) l a h k) (two : Seen (next ()) (n-l) r b h j)
    (hit : cap≤a) (extend : cap≤l+b) :
    Seen (follow x next) n (l+r) cap h (k+j) := by
  have below := one.small
  have upper := two.small
  have paid := one.work
  have tail := two.work
  unfold follow
  split
  · rename_i full
    have := one.done full
    simp only [full,↓reduceIte] at paid
    refine ⟨by dsimp [skip];omega,?_,?_,by rw [Nat.add_assoc]; exact Nat.add_le_add (by omega : x.steps≤k) tail⟩
    · intro seen
      have := two.done seen
      dsimp [skip]
      omega
    · intro short
      have := two.stop short
      dsimp [skip]
      omega
  · rename_i partial_
    refine ⟨by omega,fun h => (partial_ h).elim,?_,by omega⟩
    intro _
    have := one.stop partial_
    omega

theorem scan_seen {test : α → Bool} {xs : List (Block α h)} {d : Bool}
    (ok : Prefix test (xs.flatMap (Block.values d)) n) (size : xs.length≤4) (cap : ℕ) :
    Seen (scan d test (2^h) xs) n (xs.flatMap (Block.values d)).length cap h 5 := by
  obtain ⟨eq,done,fee⟩ := scan_spec ok
  have := ok.fits
  rw [widths] at this ⊢
  exact ⟨eq.le,fun full => eq.trans (done.mp full),
    fun more => .inl ⟨eq,lt_of_le_of_ne this (mt done.mpr more)⟩,by omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
