module

public import DCH.Splitter.ProbeJoinWalk
import Mathlib.Tactic

/-! Bound every pointer walk by progress. An expansion can advance only inside both original guards. A narrowing removes at least half of its remaining range. Both bounds survive all later color shrinkages. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


open Replay
variable {ι : Type} {n a h : ℕ} {col : ProtectedColoring n}

def valid (n a h : ℕ) : Cursor → Prop
  | .grow l r z => l+1=z ∧ n-r=l ∧ l≤min h (n-a)
  | .narrow .. => True

def limit (n a h : ℕ) : Cursor → ℕ
  | .grow l _ _ => 32*min h (n-a) - 16*l
  | .narrow l r => 8*(r-l)

private theorem towards {j : ℕ} (guard : Valid col a h)
    (test : probe col.inspect j=.right) : j<h := by
  have := guard.upper
  simp only [probe,ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,
    Bool.and_eq_true] at test
  split_ifs at test
  omega

private theorem backward {j : ℕ} (guard : Valid col a h)
    (test : probe col.inspect j=.left) : a<j := by
  have := guard.lower
  simp only [probe,ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,
    Bool.and_eq_true] at test
  split_ifs at test
  omega

private theorem growFee (l r z : ℕ) (pos : 0<z) :
    entryFee (.grow l r z) ≤ 8*(z-1)+12 := by
  simp only [entryFee,up,down]
  omega

private theorem advanceGrow {l r z : ℕ} (guard : Valid col a h)
    (was : valid n a h (.grow l r z))
    (first : probe col.inspect (min r (l+z-1))=.right)
    (second : probe col.inspect (max (min r (l+z-1)+1) (r+1-z))=.left)
    (start : Valid col l r) :
    let j := min r (l+z-1)
    let t := max (j+1) (r+1-z)
    valid n a h (.grow (j+1) (t-1) (2*z)) ∧
      entryFee (.grow (j+1) (t-1) (2*z))+limit n a h (.grow (j+1) (t-1) (2*z))
      ≤ limit n a h (.grow l r z)+12 := by
  have right := towards guard first
  have left := backward guard second
  have bound := start.bounded
  have le := start.ordered
  have one := probe_spec start (j:=min r (l+z-1)) (by rw [valid] at was;omega) (by omega)
  rw [first] at one
  have before := one.1
  have := was
  rw [valid] at this
  have two := probe_spec one.2 (j:=max (min r (l+z-1)+1) (r+1-z)) (by omega) (by omega)
  rw [second] at two
  have after := two.1
  rw [valid] at was
  have bill := growFee (min r (l+z-1)+1) (max (min r (l+z-1)+1) (r+1-z)-1) (2*z) (by omega)
  simp only [valid,limit]
  exact ⟨by omega,by omega⟩

theorem advance {old new : Cursor} (guard : Valid col a h)
    (was : valid n a h old) (start : Valid col (fringe old).1 (fringe old).2)
    (move : Replay.step col.inspect old=.next new) :
    valid n a h new ∧ entryFee new + limit n a h new ≤ limit n a h old+12 := by
  cases old with
  | narrow l r =>
    have le : l≤r := start.ordered
    rw [Replay.step] at move
    split at move <;> first | contradiction | cases move;exact ⟨trivial,by rw [entryFee,limit,limit];omega⟩
  | grow l r z =>
    have le : l≤r := start.ordered
    rw [Replay.step] at move
    split at move
    · contradiction
    · contradiction
    · cases move
      rw [valid] at was
      exact ⟨trivial,by rw [entryFee,limit,limit];omega⟩
    rename_i first
    dsimp only at move
    split at move
    · contradiction
    · contradiction
    · rename_i second;cases move;exact advanceGrow guard was first second start
    · cases move
      rw [valid] at was
      exact ⟨trivial,by rw [entryFee,limit,limit];omega⟩

theorem begin_join (guard : Valid col a h) :
    valid n a h (atPos (activateBracket guard)) ∧
      entryFee (atPos (activateBracket guard)) + limit n a h (atPos (activateBracket guard)) ≤
      64*(h-a)+12 := by
  have := guard.ordered
  have := guard.bounded
  unfold activateBracket
  dsimp only
  split
  · exact ⟨trivial,by rw [atPos,entryFee,limit];omega⟩
  · have bill := growFee 0 n 1 (by decide)
    simp only [State.start,atPos,valid,limit]
    rename_i lt
    change ¬h-a≤min a (n-h) at lt
    exact ⟨⟨trivial,by omega⟩,by omega⟩

end DCH.OracleArray.ProbeTree.Junction
