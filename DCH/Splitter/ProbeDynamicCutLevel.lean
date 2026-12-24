module

public import DCH.Splitter.ProbeDynamicCut
import Mathlib.Tactic

/-! The displacement in a pair selects a child using one comparison and at most one subtraction. The intermediate level's accumulated credit pays for borrow operations on both exposed ends. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {w lo hi : ℕ} {d : Bool} {l r : Digit (Block α h)} {m : Tower α (h+1)}
  {z : Cut α (h+1)}

theorem descend_ok
    (sum : lo+hi+1=w*(view d (join d l r m)).length)
    (left : w*l.rows.length≤lo)
    (ok : z.Valid d (w+w) (lo-w*l.rows.length) (hi-w*r.rows.length) m) :
    let cut := descend w d l r z
    cut.Valid d w lo hi (join d l r m) ∧ cut.cost≤z.cost+15 := by
  obtain ⟨seq,lt,idx,_⟩ := ok
  rw [Nat.add_mul] at idx
  unfold descend
  dsimp only
  split
  · have x := repair_back d [] (by simp) z.left l
    have y := repair_spec d [(split d z.focus).2] (by simp) z.right r
    refine ⟨complete sum ?_ (by dsimp only;omega) ?_,?_⟩
    · simp only [view_join,seq,x.1,y.1,List.flatMap_append,List.flatMap_cons,children,
        List.append_assoc,List.reverse_nil,List.nil_append,List.cons_append]
    · simp only [x.1,List.length_append,List.length_reverse,List.length_nil,flat_length,
        Nat.add_zero,Nat.mul_add,Nat.mul_left_comm w 2]
      omega
    · simp only [Cut.cost]
      have := x.2
      have := y.2
      omega
  · have x := repair_back d [(split d z.focus).1] (by simp) z.left l
    have y := repair_spec d [] (by simp) z.right r
    refine ⟨complete sum ?_ (by dsimp only;omega) ?_,?_⟩
    · simp only [view_join,seq,x.1,y.1,List.flatMap_append,List.flatMap_cons,children,
        List.append_assoc,List.reverse_singleton,List.nil_append,List.cons_append]
    · simp only [x.1,List.length_append,List.length_reverse,List.length_cons,List.length_nil,flat_length,
        Nat.zero_add,Nat.mul_add,Nat.mul_left_comm w 2,Nat.mul_one]
      omega
    · simp only [Cut.cost]
      have := x.2
      have := y.2
      omega

theorem tier_length (d : Bool) (l r : Digit (Block α h)) (m : Tower α (h+1)) :
    (view d (join d l r m)).length=l.rows.length+2*(view d m).length+r.rows.length := by
  simp only [view_join,List.length_append,List.length_reverse,flat_length]

theorem symmetric (d : Bool) (l r : Digit (Block α h)) (m : Tower α (h+1)) :
    join d l r m=join (!d) r l m := by cases d <;> rfl

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
