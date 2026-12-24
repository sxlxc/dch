module
public import DCH.Unified.Merger.SpineFront.GuardInterval
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList
def guardRowsExcept (owner : Option ℕ) (vs : List Loc) :=
  vs.filter (fun v => decide (v.shortcut ≠ owner))
def westGuard (lo hi : Loc) (vs : List Loc) := (guardRowsExcept hi.shortcut vs).getLast?.getD lo
def eastGuard (lo hi : Loc) (vs : List Loc) := (guardRowsExcept lo.shortcut vs).head?.getD hi

def repaired (g : Heap) (lo p hi : Loc) (vs : List Loc) :=
  retarget g lo p hi (westGuard lo hi vs).cache (eastGuard lo hi vs).cache

variable {τ : Params} {vs pre tail : List Loc} {lo hi : Loc}

abbrev ordered (τ : Params) (vs : List Loc) :=
  vs.Pairwise (fun v w => abscissa τ v < abscissa τ w)

theorem west_guard (ord : ordered τ (lo :: vs)) :
    westGuard lo hi vs ∈ lo :: vs ∧
    (westGuard lo hi vs = lo ∨ (westGuard lo hi vs).shortcut ≠ hi.shortcut) ∧
    ∀ v ∈ vs, v.shortcut ≠ hi.shortcut → abscissa τ v ≤ abscissa τ (westGuard lo hi vs) := by
  induction vs generalizing lo with
  | nil => simp [westGuard,guardRowsExcept]
  | cons a vs ih =>
    obtain ⟨first,ord'⟩ := List.pairwise_cons.mp ord
    obtain ⟨next,rest⟩ := List.pairwise_cons.mp ord'
    by_cases yes : a.shortcut ≠ hi.shortcut
    · have eq : westGuard lo hi (a::vs) = westGuard a hi vs := by
        simp [westGuard,guardRowsExcept,yes,List.getLast?_cons]
      rw [eq]
      obtain ⟨m,c,bound⟩ := ih ord'
      refine ⟨.tail _ m,.inr (c.elim (fun e => by rw [e]; exact yes) id),?_⟩
      intro v mv
      rcases List.mem_cons.mp mv with rfl|h
      · intro _
        rcases List.mem_cons.mp m with e|e
        · rw [e]
        exact (next _ e).le
      exact bound _ h
    have eq : westGuard lo hi (a::vs) = westGuard lo hi vs := by
      simp [westGuard,guardRowsExcept,yes]
    rw [eq]
    obtain ⟨m,c,bound⟩ := ih (List.pairwise_cons.mpr
      ⟨fun _ h => first _ (.tail _ h),rest⟩)
    refine ⟨?_,c,?_⟩
    · simp only [List.mem_cons] at m ⊢
      tauto
    intro v mv hv
    rcases List.mem_cons.mp mv with rfl|mv
    · exact (yes hv).elim
    exact bound _ mv hv

theorem east_guard (ord : ordered τ (vs ++ [hi])) :
    eastGuard lo hi vs ∈ vs ++ [hi] ∧
    (eastGuard lo hi vs = hi ∨ (eastGuard lo hi vs).shortcut ≠ lo.shortcut) ∧
    ∀ v ∈ vs, v.shortcut ≠ lo.shortcut → abscissa τ (eastGuard lo hi vs) ≤ abscissa τ v := by
  induction vs with
  | nil => simp [eastGuard,guardRowsExcept]
  | cons a vs ih =>
    obtain ⟨first,ord'⟩ := List.pairwise_cons.mp ord
    by_cases yes : a.shortcut ≠ lo.shortcut
    · have eq : eastGuard lo hi (a::vs) = a := by simp [eastGuard,guardRowsExcept,yes]
      rw [eq]
      refine ⟨by simp,.inr yes,?_⟩
      intro v m _
      rcases List.mem_cons.mp m with rfl|e
      · exact le_rfl
      exact (first _ (List.mem_append_left _ e)).le
    have eq : eastGuard lo hi (a::vs) = eastGuard lo hi vs := by simp [eastGuard,guardRowsExcept,yes]
    rw [eq]
    obtain ⟨m,c,bound⟩ := ih ord'
    refine ⟨.tail _ m,c,?_⟩
    intro z mz e
    rcases List.mem_cons.mp mz with rfl|h
    · exact (yes e).elim
    exact bound _ h e

end DCH.Unified.Merger.SpineFront
