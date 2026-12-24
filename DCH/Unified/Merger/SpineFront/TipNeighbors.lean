module
public import DCH.Unified.Merger.SpineFront.Pins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open SpineCore.Init.Ends

variable {x : Data} {A : Inputs} {τ : Params} {d : Bool} {c : Cut} {v l r : Loc}

theorem clear_tip {g : Heap} {root : ℕ} (graph : Graph x root g)
    (dir : Direction τ A x d) (ok : A.Legal) (mc : c ∈ x.cuts d)
    (mv : v ∈ x.lane d) (tip : v.point = c.left.point ∨ v.point = c.right.point) :
    v.shortcut = none := by
  obtain ⟨k,ev,mk⟩ := cut_eval dir mc
  have ends : k.left = c.left.eval τ ∧ k.right = c.right.eval τ := by
    unfold SymbolicCreate.SymShortcut.evalOption at ev
    split at ev
    · cases Option.some.inj ev
      exact ⟨rfl,rfl⟩
    contradiction
  have height : k.height (v.eval τ).1 = (v.eval τ).2 := by
    rcases tip with h | h
    · have eq : v.eval τ = k.left := by rw [ends.1, Loc.eval, Loc.eval, h]
      simp [eq, Shortcut.height]
    have eq : v.eval τ = k.right := by rw [ends.2, Loc.eval, Loc.eval, h]
    rw [eq]
    unfold Shortcut.height edgeSlope
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
    ring
  by_contra ne
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨z,mz,rfl⟩ := target graph mv hi
  obtain ⟨j,ej,hj⟩ := (dir.owners _ mv _ mz).mp hi
  have mj : j ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mz,ej⟩)
  have diff : k ≠ j := by
    rintro rfl
    exact hj.ne height
  obtain ⟨y,hy,mem⟩ := (vertex_of_lane dir.bare ok mv).1
  exact Set.disjoint_left.mp (dir.apart mk mj diff)
    (show (v.eval τ).1 ∈ k.extent _ from ⟨y,height.trans_le hy,mem⟩)
    (show (v.eval τ).1 ∈ j.extent _ from ⟨y,hj.le.trans hy,mem⟩)

theorem outside_owner (dir : Direction τ A x d) (ok : A.Legal)
    (mc : c ∈ x.cuts d) (br : Bracket (x.lane d) c l r) (mv : v ∈ x.lane d)
    (inside : (v.eval τ).1 ∈ Set.Icc (l.eval τ).1 (r.eval τ).1)
    (off : v.shortcut ≠ some c.addr) : v = l ∨ v = r := by
  have run := owner_iff dir.bare ok mc br
  have nd : ((x.lane d).map fun w => (w.eval τ).1).Nodup :=
    (List.pairwise_map.mpr ((sorted dir ok).imp fun h => ne_of_lt h)).nodup
  rcases inside.1.eq_or_lt with h | h
  · exact .inl (List.inj_on_of_nodup_map nd mv br.left h.symm)
  rcases inside.2.eq_or_lt with e | e
  · exact .inr (List.inj_on_of_nodup_map nd mv br.right e)
  exact (off ((run _ mv).mpr ⟨h,e⟩)).elim

end DCH.Unified.Merger.SpineFront
