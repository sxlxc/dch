module

public import DCH.Merger.RimLaws
import Mathlib.Tactic

/-! Fresh extreme columns preserve disjoint ownership. The new
public list consists of three matching pairs around the old list.
Filtering out the previously visible points cancels each such pair. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

variable {I J : Inputs} {d : Bool} {L : List Point}

namespace Ends
variable {e : Ends}

theorem Fresh.absent (a : e.Fresh R) (m : p∈R) : p≠e.left ∧ p≠e.right :=
  ⟨fun eq => a.left p m (congrArg Prod.fst eq.symm),
   fun eq => a.right p (Finset.mem_insert_of_mem m) (congrArg Prod.fst eq.symm)⟩

theorem Fresh.separate (a : e.Fresh R) (sub : T⊆R) (apart : Disjoint S T) :
    Disjoint (e.add S) T := by
  apply Finset.disjoint_left.mpr
  intro p m n
  obtain ⟨l,r⟩ := a.absent (sub n)
  exact Finset.disjoint_left.mp apart (((mem.mp m).resolve_left r).resolve_left l) n

theorem Fresh.filter (a : e.Fresh R) (xs ys : List Point) (sub : ys.toFinset⊆R) :
    (e.wrap ys).filter (fun p => decide (p∉e.wrap xs)) =
      ys.filter (fun p => decide (p∉xs)) := by
  have eq (p : Point) (m : p∈ys) : decide (p∉e.wrap xs)=decide (p∉xs) := by
    obtain ⟨l,r⟩ := a.absent (sub (List.mem_toFinset.mpr m))
    simp [wrap,l,r]
  have left : e.left∈e.wrap xs := by simp [wrap]
  have right : e.right∈e.wrap xs := by simp [wrap]
  rw [show e.wrap ys=e.left::(ys++[e.right]) by rfl,List.filter_cons,List.filter_append,
    List.filter_cons,List.filter_nil]
  simp only [left,right,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,List.append_nil]
  exact List.filter_congr eq

end Ends

namespace Frame
variable {f : Frame}

theorem Suitable.disjoint (h : f.Suitable R) (l : S⊆R) (r : T⊆R) (d : Disjoint S T) :
    Disjoint (f.west S) (f.east T) := by
  have one := h.a.fresh.separate r d
  have two := h.b.fresh.separate (f.inner.mono l) one.symm
  have three := h.c.fresh.separate (f.gate.mono (r.trans (f.inner.ext _))) two.symm
  have four := h.d.fresh.separate (f.outer.mono ((f.inner.mono l).trans (f.gate.ext _))) three.symm
  exact four.symm

theorem Suitable.report (h : f.Suitable R) (before : I.points⊆R) (after : J.points⊆R) :
    (f.pad I).report (f.pad J)=I.report J := by
  have sub : J.visible.toFinset⊆R :=
    fun _ m => after (upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp m)))
  have x : (f.inner.wrap J.visible).toFinset ⊆ f.first R := by
    rw [Ends.wrapped]
    exact f.inner.mono sub
  have y : (f.gate.wrap (f.inner.wrap J.visible)).toFinset ⊆ f.middle R := by
    rw [Ends.wrapped]
    exact f.gate.mono x
  rw [Inputs.report,h.visible before,h.visible after,Frame.visible,Frame.visible,
    h.c.fresh.filter _ _ y,h.b.fresh.filter _ _ x,h.a.fresh.filter _ _ sub]
  rfl

end Frame

end Rim

end DCH.Merger
