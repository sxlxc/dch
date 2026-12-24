module

public import DCH.Splitter.ProbeScalar
public import DCH.Splitter.ProtectedSlice
import Mathlib.Tactic

/-! All unsuccessful searches on shrinking colors form one path. Replaying only the latest unsuccessful coloring recovers the exact saved bracket, even if the red and blue portions overlap. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

variable {s t : Cursor} {k : ℕ}

def Covered (c : ProtectedColoring n) := ∀i,¬c.Uncolored i

theorem Covered.order (h : Covered c) : c.beforeBlue.val≤c.redEnd.val := by
  by_contra! ne
  exact h c.beforeBlue.val ⟨ne,le_rfl⟩

theorem direction (old : Covered c) (new : Covered d) (hm : c.Shrinks d) (j : ℕ) :
    (probe c.inspect j=.left → probe d.inspect j=.left) ∧
    (probe c.inspect j=.right → probe d.inspect j=.right) := by
  have := old.order
  have := new.order
  obtain ⟨l,r⟩ := hm
  have rule {v : ProtectedColoring n} (cover : Covered v) :
      probe v.inspect j=if v.redEnd.val<j then .left else
        if j<v.beforeBlue.val then .right else .suspend := by
    have := cover.order
    simp only [probe,ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.and_eq_true]
    split_ifs <;> first | rfl | omega
  rw [rule old,rule new]
  split_ifs <;> simp <;> omega

theorem Route.stable (p : Route c.inspect s t k) (old : Covered c) (new : Covered d)
    (hm : c.Shrinks d) : Route d.inspect s t k := by
  induction p with
  | initial => exact .initial
  | @next x y m _ move ih =>
    refine .next ih ?_
    have dirs := direction old new hm
    cases x with
    | narrow a b =>
      rw [step] at move ⊢
      split at move <;> rename_i e <;> first
        | contradiction
        | rw [(dirs _).1 e];exact move
        | rw [(dirs _).2 e];exact move
    | grow a b z =>
      rw [step] at move ⊢
      split at move <;> rename_i e <;> first
        | contradiction
        | rw [(dirs _).1 e];exact move
        | rw [(dirs _).2 e]
      dsimp only at move ⊢
      split at move <;> rename_i g <;> first
        | contradiction
        | rw [(dirs _).1 g];exact move
        | rw [(dirs _).2 g];exact move

def ValidHistory (st : State c) :=
  Covered c ∧ Route c.inspect (start n) (atPos st) st.moves ∧ step c.inspect (atPos st)=.pause

theorem initial : ValidHistory (State.start (Slice.all n)) := by
  refine ⟨?_,.initial,?_⟩
  · intro i
    simp [ProtectedColoring.Uncolored,Slice.all]
    omega
  · change step (Slice.all n).inspect (start n)=.pause
    simp [step,probe,ProtectedColoring.inspect,start,Slice.all]

def EndsAt (read : Bits) (src : Cursor) (clock : ℕ) (r : OracleArray.State.Reply c) : Prop :=
  match r with
  | .split i _ => ∃final k, Route read src final k ∧ step read final=Choice.found i ∧ clock=k+1
  | .pause next _ => ∃k, Route read src (atPos next) k ∧ step read (atPos next)=Choice.pause ∧ clock=k+1

theorem path (s : State c) (f : Oracle c) :
    EndsAt c.inspect (atPos s) (s.query f).rounds (s.query f).reply := by
  have same := (exact_step s f).symm
  rw [OracleArray.State.query]
  split
  · rename_i i hit bound eq
    rw [eq,erase] at same
    exact ⟨_,0,.initial,same,rfl⟩
  · rename_i covered eq
    rw [eq,erase] at same
    exact ⟨0,.initial,same,rfl⟩
  · rename_i next inc smaller eq
    rw [eq,erase] at same
    have rest := path next f
    dsimp only
    cases r : (next.query f).reply with
    | split i ok =>
      rw [r,EndsAt] at rest
      obtain ⟨x,j,trail,last,charge⟩ := rest
      exact ⟨x,j+1,.push same trail,last,by omega⟩
    | pause later cov =>
      rw [r,EndsAt] at rest
      obtain ⟨j,trail,last,charge⟩ := rest
      exact ⟨j+1,.push same trail,last,by omega⟩
termination_by s.width

end Replay
end DCH.OracleArray.ProbeTree
