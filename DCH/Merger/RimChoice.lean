module

public import DCH.Merger.RimPair
import Mathlib.Tactic

/-! Place the hidden ends between the two outermost visible
columns. Only two new columns per input and per side are needed. -/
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

open Filter

theorem exists_fit (R : Finset Point) (s t : ℝ) :
    ∃e : Ends,e.Fit R ∧ e.left.1=s ∧ e.right.1=t := by
  obtain ⟨i,u⟩ := (low R s).exists
  obtain ⟨j,v⟩ := (low (insert (s,i) R) t).exists
  exact ⟨⟨(s,i),(t,j)⟩,⟨u,v⟩,rfl,rfl⟩

theorem outside (R : Finset Point) : ∃e : Ends,e.Fit R ∧ e.Around R := by
  have l : ∀ᶠ x in atBot,∀p∈R,x<p.1 :=
    (eventually_all_finset _).mpr (fun _ _ => eventually_lt_atBot _)
  have r : ∀ᶠ x in atTop,∀p∈R,p.1<x :=
    (eventually_all_finset _).mpr (fun _ _ => eventually_gt_atTop _)
  obtain ⟨s,hs⟩ := l.exists
  obtain ⟨t,ht,lt⟩ := (r.and (eventually_gt_atTop s)).exists
  obtain ⟨e,h,le,re⟩ := exists_fit R s t
  exact ⟨e,h,by rw [le,re];exact lt,by rw [le];exact hs,by rw [re];exact ht⟩

structure Between (e f : Ends) (R : Finset Point) : Prop where
  inner : e.Around R
  low : f.left.1<e.left.1
  high : e.right.1<f.right.1

theorem Around.enclose (e : Ends) (a : f.Around (e.add R)) :
    f.left.1<e.left.1 ∧ e.right.1<f.right.1 :=
  ⟨a.before _ (mem.mpr (.inr (.inl rfl))),a.after _ (mem.mpr (.inl rfl))⟩

theorem middle (b : e.Around R) (a : f.Around (e.add R)) :
    ∃g : Ends,g.Fit (f.add (e.add R)) ∧ g.Between f (e.add R) := by
  obtain ⟨lo,hi⟩ := a.enclose e
  obtain ⟨s,u,v⟩ := exists_between lo
  obtain ⟨t,w,z⟩ := exists_between hi
  obtain ⟨g,h,eq,eq'⟩ := exists_fit (f.add (e.add R)) s t
  have pos := (v.trans b.width).trans w
  refine ⟨g,h,⟨?_,?_,?_⟩,by rw [eq];exact u,by rw [eq'];exact z⟩
  · rwa [eq,eq']
  · intro p m
    rw [eq]
    rcases mem.mp m with rfl|rfl|m
    · exact v.trans b.width
    · exact v
    · exact v.trans (b.before _ m)
  · intro p m
    rw [eq']
    rcases mem.mp m with rfl|rfl|m
    · exact w
    · exact b.width.trans w
    · exact (b.after _ m).trans w

end Ends

end Rim

end DCH.Merger
