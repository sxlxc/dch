module

public import DCH.Merger.RimSplice
import Mathlib.Tactic

/-! Both neighbors now exist, including for a singleton input.
The outermost vertices serve only to maintain the crossing boundaries. -/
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

variable {xs : List Point} {g : Ends}

theorem neighborhood (m : p∈xs) (bounded : e.Bounds (f.wrap xs)) (g : Ends) :
    ∃lo hi,e.Window (g.wrap (f.wrap xs)) p lo hi := by
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp m
  let u := f.left::pre
  let v := rest++[f.right]
  have l : u≠[] := by simp [u]
  have r : v≠[] := by simp [v]
  have lo := List.getLast_mem l
  have hi := List.head_mem r
  have first : g.wrap (f.wrap (pre++p::rest))=(g.left::u)++p::(v++[g.right]) := by
    simp [wrap,u,v,List.append_assoc]
  have sub : f.wrap (pre++p::rest)=u++p::v := by simp [wrap,u,v]
  rw [sub] at bounded
  refine ⟨u.getLast l,v.head r,⟨_,_,first,?_,?_⟩,(bounded _ (List.mem_append_left _ lo)).1,
    (bounded _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi))).2⟩
  · rw [List.getLast?_cons_of_ne_nil l,List.getLast?_eq_some_getLast l]
  · rw [List.head?_append,List.head?_eq_some_head r]
    rfl

theorem Around.bounds (h : e.Around R) (sub : xs.toFinset⊆R) : e.Bounds (e.wrap xs) := by
  intro z m
  rw [←List.mem_toFinset,wrapped,mem] at m
  rcases m with rfl|rfl|m
  · exact ⟨h.width.le,le_refl _⟩
  · exact ⟨le_refl _,h.width.le⟩
  · exact ⟨(h.before _ (sub m)).le,(h.after _ (sub m)).le⟩

theorem Around.enclosed (h : e.Around (f.add R)) (sub : xs.toFinset⊆R) : e.Bounds (f.wrap xs) := by
  intro z m
  have seen := (f.mono sub) (f.wrapped xs ▸ List.mem_toFinset.mpr m)
  exact ⟨(h.before _ seen).le,(h.after _ seen).le⟩

end Ends

end Rim

end DCH.Merger
