module

public import DCH.Merger.RimWings
import Mathlib.Tactic

/-! The input edit commutes with the addition of the two
endpoints. Shrinking is preserved by taking the union with the very
same fixed points on each side. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

namespace Ends

variable {e f : Ends}

variable {L xs : List Point}

theorem member (e : Ends) (m : p∈xs) : p∈e.wrap xs := by simp [wrap,m]

theorem insert_shrinks (p : Point) (h : upperClosure T ⊆ upperClosure S) :
    upperClosure (insert p T : Finset Point) ⊆ upperClosure (insert p S : Finset Point) := by
  apply upperClosure_min
  intro z m
  rcases Finset.mem_insert.mp m with rfl|m
  · exact subset_upperClosure _ (Finset.mem_insert_self ..)
  exact upperClosure_mono (show (↑S : Set Point) ⊆ ↑(insert p S : Finset Point) from Finset.subset_insert ..)
    (h (subset_upperClosure _ m))

theorem shrink (e : Ends) (h : upperClosure T ⊆ upperClosure S) :
    upperClosure (e.add T) ⊆ upperClosure (e.add S) :=
  insert_shrinks _ (insert_shrinks _ h)

theorem splice_append (L ys : List Point) (m : p∈xs) :
    splice p L (xs++ys)=splice p L xs++ys := by
  induction xs with
  | nil => cases m
  | cons z xs ih =>
    rw [List.cons_append,splice,splice]
    split
    next => rw [List.append_assoc]
    next ne =>
      rw [ih ((List.mem_cons.mp m).resolve_left (Ne.symm ne)),List.cons_append]

theorem commute (L : List Point) (fresh : p≠e.left) (m : p∈xs) :
    splice p L (e.wrap xs)=e.wrap (splice p L xs) := by
  change splice p L (e.left::(xs++[e.right]))=_
  rw [splice,ite_eq_right fresh.symm,splice_append L _ m]
  rfl

def Bounds (e : Ends) (xs : List Point) :=
  ∀z∈xs,e.left.1≤z.1 ∧ z.1≤e.right.1

structure Window (g : Ends) (xs : List Point) (p : Point) (lo hi : Point) : Prop where
  cut : ∃pre tail,xs=pre++p::tail ∧ pre.getLast?=some lo ∧ tail.head?=some hi
  before : g.left.1≤lo.1
  after : hi.1≤g.right.1

end Ends

end Rim

end DCH.Merger
