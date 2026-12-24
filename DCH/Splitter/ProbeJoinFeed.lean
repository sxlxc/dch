module

public import DCH.Splitter.ProbeJoinRelease
import Mathlib.Tactic

/-! From the left block's last pointer and the right block's first pointer, a pass over just the untransferred deque yields every adjacent pair for the retained bisection. No prefix of either block is traversed. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


variable {α : Type} {a h n m : ℕ} {c : ProtectedColoring n}

theorem clipped {row : ℕ → α} (upper : ℕ) :
    Feeds row (tails row upper) (upper+1) := feeds _ _

inductive Prepare (left right : α) (items : List α) : Node α → ℕ → Prop
  | run {p k t u node}
      (read : Collect right left items p k t) (make : Narrow k p node [] u) :
      Prepare left right items node (t+u)

theorem prepare (row : ℕ → α) (lo hi : ℕ) (ord : lo≤hi) :
    ∃t, Prepare (row lo) (row (hi+1)) (segment row (lo+1) (hi-lo))
      (layout row lo (hi+1) 0) t ∧ t≤40*(hi-lo)+43 := by
  have sweep := collect (row (hi+1)) (row lo) (segment row (lo+1) (hi-lo))
  rw [segment_length] at sweep
  obtain ⟨m,load,fee⟩ := (clipped (row:=row) hi).narrow lo (hi+1) (by omega) le_rfl
  simp only [tails,ord,ite_true,Nat.not_succ_le_self,ite_false] at load
  rw [show hi+1-lo=hi-lo+1 by omega] at load
  exact ⟨_,.run sweep load,by omega⟩

theorem prepared (row : ℕ → α) (ok : Valid c a h) (small : h-a≤min a (n-h)) :
    ∃t, Prepare (row a) (row (h+1)) (segment row (a+1) (h-a))
      (atState row (activateBracket ok)) t ∧
      t≤40*(h-a)+43 ∧ (atState row (activateBracket ok)).cells≤h-a+1 := by
  obtain ⟨t,run,fee⟩ := prepare row a h ok.ordered
  have cells := layout_cells row a (h+1) 0
  have ord := ok.ordered
  simp only [activateBracket,small,dite_eq_left,atState]
  exact ⟨t,run,fee,by omega⟩

theorem segment_eq (row : ℕ → α) (ys : List α)
    (keys : ∀ i (hi : i<ys.length), ys[i]=row (a+1+i)) :
    segment row (a+1) ys.length=ys := by
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih =>
    have head_ : y=row (a+1) := keys 0 (by simp)
    rw [List.length_cons,segment,←head_]
    refine congrArg (y::·) (ih (a:=a+1) ?_)
    intro i hi
    rw [show a+1+1+i=a+1+(i+1) by omega]
    exact keys (i+1) (by simp [hi])

end DCH.OracleArray.ProbeTree.Junction
