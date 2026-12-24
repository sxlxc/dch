module

public import DCH.Merger.TieSend
import Mathlib.Tactic

/-! The external address schedule depends only on list order, even with two different auxiliary frames or perturbations. Three permanent visible records precede the first real vertex. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical

namespace Book

open Cslib.Algorithms.Lean
variable {w : Book} {name refs next : Point → ℕ} {U V : Set Point} {p q : Point}
  {i j : ℕ} {xs : List Point}

def first (I : Inputs) := extend 3 (fun _ => 0) I.visible
def initialCount (I : Inputs) := 6+I.visible.length

theorem extend_append (i : ℕ) (name : Point → ℕ) (xs ys : List Point) :
    extend i name (xs++ys)=extend (i+xs.length) (extend i name xs) ys := by
  induction xs generalizing i name with
  | nil => rfl
  | cons q xs ih =>
    rw [List.cons_append,extend,ih,extend,List.length_cons]
    rw [show i+1+xs.length=i+(xs.length+1) by omega]

theorem agree {a b : Point → ℕ} (i : ℕ) (m : p∈xs) :
    extend i a xs p=extend i b xs p := by
  induction xs generalizing i a b with
  | nil => simp at m
  | cons q xs ih =>
    rw [extend,extend]
    by_cases tail : p∈xs
    · exact ih _ tail
    obtain rfl := (List.mem_cons.mp m).resolve_right tail
    rw [untouched tail,untouched tail,Function.update_self,Function.update_self]

variable {I Y : Inputs} {R : Finset Point} {f : Rim.Frame}

theorem framed (h : f.Suitable R) (sub : I.points⊆R) (m : p∈I.visible) :
    extend 0 (fun _ => 0) (f.pad I).visible p=first I p := by
  have mem := sub (visible_point m)
  have one := (h.a.fresh.absent mem).2
  have two := (h.b.fresh.absent (f.inner.ext _ mem)).2
  have three := (h.c.fresh.absent (f.gate.ext _ (f.inner.ext _ mem))).2
  have tail : p∉[f.inner.right,f.gate.right,f.outer.right] := by simp [one,two,three]
  have shape := h.visible sub
  have whole : (f.pad I).visible=f.outer.left::f.gate.left::f.inner.left::
      (I.visible++[f.inner.right,f.gate.right,f.outer.right]) := by
    rw [shape]
    simp [Rim.Frame.visible,Rim.Ends.wrap,List.append_assoc]
  rw [whole,extend,extend,extend,extend_append,untouched tail]
  exact agree 3 m

theorem framed_count (h : f.Suitable R) (sub : I.points⊆R) :
    (f.pad I).visible.length=initialCount I := by
  rw [h.visible sub]
  simp [Rim.Frame.visible,Rim.Ends.wrap,initialCount]
  omega

theorem extend_agree (names : ∀q∈I.visible,name q=next q)
    (m : p∈Y.visible) (i : ℕ) :
    extend i name (I.report Y) p=extend i next (I.report Y) p := by
  by_cases old : p∈I.visible
  · have no : p∉I.report Y := fun h => of_decide_eq_true (List.mem_filter.mp h).2 old
    rw [untouched no,untouched no,names _ old]
  · exact agree i (List.mem_filter.mpr ⟨m,decide_eq_true old⟩)

end Book

end DCH.Merger.Tie
