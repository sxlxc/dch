module

public import DCH.Merger.SearchSpineLine
import Mathlib.Tactic

/-! How to cut a tiled list at its extremal cells. All decompositions here are proof data. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

theorem Line.split (h : Line a c (xs++ys)) :
    ∃b, Line a b xs ∧ Line b c ys := by
  induction xs generalizing a with
  | nil => exact ⟨a,.nil _,h⟩
  | cons x xs ih =>
    cases h with
    | cons _ width tail =>
      obtain ⟨b,pre,post⟩ := ih tail
      exact ⟨b,.cons x width pre,post⟩

theorem Line.of_nil (h : Line a b []) : b=a := by cases h; rfl

theorem Line.singleton (h : Line a b [x]) : a=x.1 ∧ b=x.2.1 := by
  cases h with
  | cons _ _ tail => exact ⟨rfl,tail.of_nil⟩

theorem Line.empty (h : Line a a xs) : xs=[] := by
  by_contra ne
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil xs ne
  exact (h.bounds m).2.1.not_ge ((h.bounds m).2.2.trans (h.bounds m).1)

theorem Line.trimFirst (h : Line x.1 b xs) (m : x∈xs) :
    ∃ys, xs=x::ys ∧ Line x.2.1 b ys := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  obtain ⟨c,pre,tail⟩ := h.split
  cases tail with
  | cons _ _ after =>
    rw [pre.empty,List.nil_append]
    exact ⟨r,rfl,after⟩

theorem Line.trimLast (h : Line a x.2.1 xs) (m : x∈xs) :
    ∃ys, xs=ys++[x] ∧ Line a x.1 ys := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  obtain ⟨c,pre,tail⟩ := h.split
  cases tail with
  | cons _ _ after =>
    rw [after.empty]
    exact ⟨l,rfl,pre⟩

theorem Line.takeLeft (p : Line a b xs) (h : Line a c ys) (sub : xs⊆ys) :
    ∃rest, ys=xs++rest ∧ Line b c rest := by
  induction p generalizing ys with
  | nil => exact ⟨ys,rfl,h⟩
  | @cons _ x rem width tail ih =>
    obtain ⟨zs,rfl,left⟩ := h.trimFirst (sub List.mem_cons_self)
    have keep : rem ⊆ zs := by
      intro y m
      rcases List.mem_cons.mp (sub (List.mem_cons_of_mem x m)) with eq|mem
      · subst y
        exact (width.not_ge (tail.bounds m).1).elim
      · exact mem
    obtain ⟨rest,rfl,after⟩ := ih left keep
    exact ⟨rest,rfl,after⟩

theorem Line.takeRight (q : Line b c xs) (h : Line a c ys) (sub : xs⊆ys) :
    ∃rest, ys=rest++xs ∧ Line a b rest := by
  induction xs using List.reverseRecOn generalizing c ys with
  | nil => cases q; exact ⟨ys,(List.append_nil _).symm,h⟩
  | append_singleton xs x ih =>
    obtain ⟨d,pre,last⟩ := q.split
    obtain ⟨rfl,rfl⟩ := last.singleton
    obtain ⟨zs,rfl,right⟩ := h.trimLast (sub (List.mem_append_right xs (List.mem_singleton_self x)))
    have keep : xs⊆zs := by
      intro y m
      rcases List.mem_append.mp (sub (List.mem_append_left [x] m)) with mem|eq
      · exact mem
      · obtain rfl := List.mem_singleton.mp eq
        exact ((pre.bounds m).2.1.not_ge (pre.bounds m).2.2).elim
    obtain ⟨rest,rfl,before⟩ := ih pre right keep
    exact ⟨rest,List.append_assoc ..,before⟩

theorem Line.keepFrame {d : Point} (p : Line a b xs) (q : Line c d zs)
    (h : Line a d as') (parts : as'.Perm (xs++(ys++zs))) :
    ∃mid, as'=xs++(mid++zs) ∧ mid.Perm ys := by
  obtain ⟨tail,rfl,after⟩ := p.takeLeft h fun _ m =>
    parts.mem_iff.mpr (List.mem_append_left _ m)
  have perm := (List.perm_append_left_iff _).mp parts
  obtain ⟨mid,rfl,_⟩ := q.takeRight after fun _ m =>
    perm.mem_iff.mpr (List.mem_append_right _ m)
  exact ⟨mid,rfl,(List.perm_append_right_iff _).mp perm⟩

end Spine
end DCH.Merger.ReversePatch
