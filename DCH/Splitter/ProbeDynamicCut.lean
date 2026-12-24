module

public import DCH.Splitter.ProbeDynamicDigit
import Mathlib.Tactic

/-! Every level split rebuilds the two exposed ends and reuses both outside digits. Interior steps make exactly one call on the middle level. The returned index is again a displacement into the selected block. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {w lo hi : ℕ} {d : Bool} {l r : Digit (Block α h)} {m : Tower α (h+1)}
  {a b : List (Block α h)} {p : Block α h} {i : ℕ}

def outer (d : Bool) (a : List (Block α h)) (p : Block α h) (i : ℕ) (b : List (Block α h))
    (len : a.length+1+b.length≤4) (m : Tower α (h+1)) (r : Digit (Block α h)) : Cut α h :=
  let res := repair d b (by omega) m r
  ⟨small d a (by omega),p,i,res.1,res.2+1⟩

def opposite (w : ℕ) (z : Cut α h) : Cut α h :=
  ⟨z.right,z.focus,w-1-z.offset,z.left,z.steps⟩

def descend (w : ℕ) (d : Bool) (l r : Digit (Block α h)) (z : Cut α (h+1)) : Cut α h :=
  let pair := split d z.focus
  if z.offset<w then
    let x := repair (!d) [] (by simp) z.left l
    let y := repair d [pair.2] (by simp) z.right r
    ⟨x.1,pair.1,z.offset,y.1,z.steps+x.2+y.2+1⟩
  else
    let x := repair (!d) [pair.1] (by simp) z.left l
    let y := repair d [] (by simp) z.right r
    ⟨x.1,pair.2,z.offset-w,y.1,z.steps+x.2+y.2+1⟩

theorem outer_ok (z : Pick w lo l.rows a p i b) (len : a.length+1+b.length≤4)
    (sum : lo+hi+1=w*(view d (join d l r m)).length) :
    let y := outer d a p i b len m r
    y.Valid d w lo hi (join d l r m) ∧ y.cost≤bank (join d l r m)+10 := by
  have small_ := small_spec (α:=α) d a (by omega)
  have back := repair_spec d b (by omega) m r
  obtain ⟨seq,lt,idx⟩ := z.spec
  refine ⟨complete sum ?_ lt ?_,?_⟩
  · simp only [outer,view_join,small_.1,back.1,seq,List.append_assoc,List.cons_append]
  · simp only [outer,small_.1,idx]
  · simp only [outer,Cut.cost,bank_join]
    have := small_.2
    have := back.2
    omega

theorem flat_length (d : Bool) (xs : List (Block α (h+1))) :
    (xs.flatMap (children d)).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have size : (children d p).length=2 := rfl
    omega

theorem repair_back (d : Bool) (xs : List (Block α h)) (le : xs.length≤4)
    (m : Tower α (h+1)) (l : Digit (Block α h)) :
    let z := repair (!d) xs le m l
    view d z.1=l.rows++(view d m).flatMap (children d)++xs.reverse ∧
      z.2+bank z.1≤bank m+7 := by
  obtain ⟨order,fee⟩ := repair_spec (!d) xs le m l
  refine ⟨?_,fee⟩
  have same := view_flip (!d) (repair (!d) xs le m l).1
  rw [Bool.not_not,order,List.reverse_append,List.reverse_append,List.reverse_reverse,view_flip] at same
  have rev (v : List (Block α (h+1))) :
      (v.reverse.flatMap (children (!d))).reverse=v.flatMap (children d) := by
    induction v with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_append,ih,children_flip]
  rwa [rev,←List.append_assoc] at same

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
