module

public import DCH.Splitter.ProbeDynamicPathBudget
import Mathlib.Tactic

/-! An ascent crosses both extremal digits. The second test uses the predecessor of the first item of the right digit. This also handles an empty middle, with no traversal of a subtree. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {n lo hi k allowance spent : ℕ} {c : ProtectedColoring n} {row : ℕ → α}
  {a : α} {t : Tape α} {test : α → Bool × Bool}

theorem Block.first (b : Block α h) : (b.values false).head?=some b.lo := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Block.values,List.head?_append,ih]
    obtain ⟨_,_,v⟩ := b
    cases v
    rfl

theorem last_digit (xs : List (Block α h)) (pos : xs≠[]) :
    (xs.flatMap (Block.values false)).getLast?=some (xs.getLast pos).hi ∧
    (xs.reverse.flatMap (Block.values false)).head?=some (xs.getLast pos).lo := by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs x _ =>
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.reverse_append,List.reverse_singleton,List.singleton_append,List.getLast?_append,
      List.head?_append,Block.last_eq,Block.first,Block.last,Bool.false_eq_true,↓reduceIte,
      List.getLast_append_singleton]
    exact ⟨rfl,rfl⟩

theorem tier {l r : Digit (Block α h)} {m : Tower α (h+1)}
    (ok : t.Maps n row) (live : Marks n row test c)
    (old : Ready row c lo hi k spent ⟨a,.rise (.tier l r m)⟩)
    (cap : Bound c allowance) (short : k≤allowance) :
    Sound row c allowance spent (choose t test a (.rise (.tier l r m))) := by
  have same := old.steps
  change h=k ∧ spent=k at same
  obtain ⟨e,f⟩ := same
  subst k spent
  have seq := old.seq
  change Fits row lo hi (values false (join false l r m)) at seq
  rw [values_join] at seq
  obtain ⟨one,two⟩ := seq.parts
  obtain ⟨center,last⟩ := two.parts
  let i := lo+(l.rows.flatMap (Block.values false)).length
  let j := i+(values false m).length
  have left : lo ≤ i := Nat.le_add_right _ _
  have middle : i ≤ j := Nat.le_add_right _ _
  have right : j ≤ hi := by have eq := last.1;exact Nat.le.intro eq
  have lp : l.rows≠[] := List.ne_nil_of_length_pos l.small.1
  have rp : r.rows≠[] := List.ne_nil_of_length_pos r.small.1
  have x : (l.rows.getLast lp).hi=row i := one.last (last_digit _ lp).1
  have y : t.prev (r.rows.getLast rp).lo=row j := by
    rw [last.first (last_digit _ rp).2,(ok j (right.trans old.valid.bounded)).2]
  have lo_cost : 2^(h+1) ≤ i+1 := by
    have := old.lower
    have len := Nat.mul_le_mul_left (2^h) l.small.1
    unfold i
    rw [widths,pow_succ]
    omega
  have hi_cost : 2^(h+1)≤n-j+1 := by
    have := old.upper
    have := old.valid.bounded
    have len := Nat.mul_le_mul_left (2^h) r.small.1
    have eq : j+(r.rows.reverse.flatMap (Block.values false)).length=hi := last.1
    rw [widths,List.length_reverse] at eq
    rw [pow_succ]
    omega
  rw [choose,expandAt]
  rw [x,y,show a=row lo from old.first]
  apply rule (z:=fun _ => turn t test (row j) ⟨row i,.rise m⟩ ⟨row j,.strip r.rows.reverse⟩)
    ok live old.valid rfl left (middle.trans right)
  · intro _ _ br
    apply old.restrict (u:=.strip l.rows) short le_rfl (middle.trans right) br one
    rw [Cost]
    have := l.small.2
    omega
  intro moves _ br
  rw [turn]
  apply rule (z:=fun _ => .next ⟨row j,.strip r.rows.reverse⟩) ok live br rfl middle right
  · intro left_ _ valid
    exact ⟨i,j,h+1,cap i j (h+1) moves left_ lo_cost hi_cost,
      valid,lo_cost,hi_cost,⟨rfl,rfl⟩,rfl,center⟩
  · intro _ _ valid
    apply old.restrict (u:=.strip r.rows.reverse) short (left.trans middle) le_rfl valid last
    rw [Cost,List.length_reverse]
    have := r.small.2
    omega

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
