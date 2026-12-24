module

public import DCH.Merger.ReversePatchDivide
public import DCH.Merger.ReversePatchInsert
import Mathlib.Tactic

/-! Rejoin the unchanged exteriors after installation. The old and new intervals may be empty independently. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Cslib.Algorithms.Lean
open scoped Classical

namespace Links

variable {a b i j l r : Ref} {x y : Slot} {xs ys zs : Tape} {g h : Store} {t : ℕ}


variable {old : Tape}

theorem relink (p : Path g none (xs++(old++zs)) none) (nd : Pieces xs ys zs) :
    Path (insert g (last none xs) (first zs none) ys).ret none (xs++(ys++zs)) none := by
  obtain ⟨left,_,right⟩ := divide p
  have center := path_insert g _ _ nd.middle nd.low_off nd.high_off
  have pre := center.first_edge
  rw [←first_append] at pre
  refine path_append.mpr ⟨left.left nd.low ?_ ?_ pre,path_append.mpr ⟨center,
    right.right nd.high ?_ ?_ center.last_edge⟩⟩
  · intro i m ne
    apply next_same
    exact fun k => (List.mem_cons.mp k).elim ne
      (fun v => nd.left i m (List.mem_append_left _ v))
  · intro i m
    apply prev_same
    intro hit
    rcases List.mem_append.mp hit with k|k
    · exact nd.left i (.tail _ m) (List.mem_append_left _ k)
    · obtain rfl := List.mem_singleton.mp k
      exact nd.right _ (first_mem zs none) (List.mem_append_left _ m)
  · intro i m
    apply next_same
    intro hit
    rcases List.mem_cons.mp hit with k|k
    · subst i
      exact nd.left _ (last_mem none xs) (List.mem_append_right _ m)
    · exact nd.right i (List.mem_append_left _ m) (List.mem_append_right _ k)
  · intro i m ne
    apply prev_same
    intro hit
    rcases List.mem_append.mp hit with k|k
    · exact nd.right i m (List.mem_append_right _ k)
    · exact ne (List.mem_singleton.mp k)

def Holds (g : Store) (xs : Tape) := ∀ i x, g.payload i=some x ↔ x∈xs ∧ i=ref x

theorem holds_insert (base : Holds g (xs++zs)) (nd : Pieces xs ys zs) :
    Holds (insert g l r ys).ret (xs++(ys++zs)) := by
  intro i x
  by_cases present : i∈refs ys
  · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp present
    rw [inserted _ _ _ nd.middle mem,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨List.mem_append_right _ (List.mem_append_left _ mem),rfl⟩
    · rintro ⟨m,eq⟩
      have here : ref y∈refs ys := List.mem_map_of_mem mem
      rcases List.mem_append.mp m with left|m
      · exact False.elim (nd.off _ here (List.mem_append_left _ (eq.symm ▸ List.mem_map_of_mem left)))
      rcases List.mem_append.mp m with mid|right
      · exact List.inj_on_of_nodup_map nd.middle mem mid eq
      · exact False.elim (nd.off _ here (List.mem_append_right _ (eq.symm ▸ List.mem_map_of_mem right)))
  · rw [payload_same _ _ _ present,base]
    simp only [List.mem_append]
    have off : i=ref x → x∉ys := fun eq h => present (eq.symm ▸ List.mem_map_of_mem h)
    tauto

end Links
end DCH.Merger.ReversePatch
