module

public import DCH.Merger.ReversePatchFrame
import Mathlib.Tactic

/-! Separate the three parts of a linked thread, retaining the two boundary fingers. The uniqueness assumption will follow from the geometric order of the stored cells. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Cslib.Algorithms.Lean
open scoped Classical

namespace Links

variable {a b i j l r : Ref} {x y : Slot} {xs ys zs : Tape} {g h : Store} {t : ℕ}


structure Pieces (xs ys zs : Tape) : Prop where
  low : (none::refs xs).Nodup
  middle : (refs ys).Nodup
  high : (refs zs++[none]).Nodup
  left : ∀i∈none::refs xs,i∉refs ys++refs zs
  right : ∀i∈refs zs++[none],i∉refs xs++refs ys

theorem pieces (nd : (refs (xs++(ys++zs))).Nodup) : Pieces xs ys zs := by
  simp only [refs,List.map_append] at nd
  have nd' : (refs xs++(refs ys++refs zs)).Nodup := nd
  have early : ((none::refs xs)++(refs ys++refs zs)).Nodup := by
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_,nd'⟩
    simp only [List.mem_append,not_or]
    exact ⟨disjoint_header _,disjoint_header _,disjoint_header _⟩
  have late : ((refs xs++refs ys)++(refs zs++[none])).Nodup := by
    rw [List.append_assoc,←List.append_assoc (refs ys),←List.append_assoc]
    exact List.nodup_append'.mpr ⟨nd',List.nodup_singleton _,by
      intro i m n
      have := List.mem_singleton.mp n
      subst i
      simp only [List.mem_append] at m
      exact m.elim (disjoint_header _) (fun p => p.elim (disjoint_header _) (disjoint_header _))⟩
  exact ⟨(List.nodup_append.mp early).1,(List.nodup_append.mp (List.nodup_append.mp nd').2.1).1,
    (List.nodup_append.mp late).2.1,fun _ m n => early.disjoint m n,fun _ n m => late.disjoint m n⟩

theorem Pieces.off (nd : Pieces xs ys zs) (i : Ref) (m : i∈refs ys) : i∉refs xs++refs zs := by
  intro h
  rcases List.mem_append.mp h with low|high
  · exact nd.left i (.tail _ low) (List.mem_append_left _ m)
  · exact nd.right i (List.mem_append_left _ high) (List.mem_append_right _ m)

theorem Pieces.low_off (nd : Pieces xs ys zs) : last none xs∉refs ys :=
  fun m => nd.left _ (last_mem none xs) (List.mem_append_left _ m)

theorem Pieces.high_off (nd : Pieces xs ys zs) : first zs none∉refs ys :=
  fun m => nd.right _ (first_mem zs none) (List.mem_append_right _ m)

theorem divide (p : Path g none (xs++(ys++zs)) none) :
    Path g none xs (first (ys++zs) none) ∧
    Path g (last none xs) ys (first zs none) ∧ Path g (last (last none xs) ys) zs none :=
  ⟨(path_append.mp p).1,path_append.mp (path_append.mp p).2⟩

end Links
end DCH.Merger.ReversePatch
