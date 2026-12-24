module
public import DCH.Unified.Merger.SpineFront.Required
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Set
variable {A I : Inputs} {ys : List Point} {τ : Params} {x : Data} {k : Shortcut}

theorem Five.real_tip (shape : Five A ys) (ok : A.Legal)
    (vl : k.left ∈ upperVertices A.right.toFinset) (vr : k.right ∈ upperVertices A.right.toFinset)
    (eff : k.effective A.right.toFinset)
    (safe : k.Local (upperClosure A.left.toFinset) (upperClosure A.right.toFinset)) :
    k.left ∈ ys ∨ k.right ∈ ys := by
  obtain ⟨_,o,l,r,z,h,g,j,n,left,right,vis,_⟩ := shape
  obtain ⟨q,mq,lt⟩ := eff
  obtain ⟨u,v⟩ := (strict_iff_inside vl vr mq).mp lt
  have guard (p : Point) (m : p ∈ upperVertices A.right.toFinset) (off : p ∉ ys) :
      p = h ∨ p = g ∨ p = j ∨ p = n := by
    simpa [right,off] using List.mem_toFinset.mp (upperVertices_subset _ m)
  have inc := (BaseChain.of_canonical ok.2).increasing
  have bound (p : Point) (m : p ∈ upperVertices A.right.toFinset) :
      (p = h ∨ g.1 ≤ p.1) ∧ (p = n ∨ p.1 ≤ j.1) := by
    have mem := List.mem_toFinset.mp (upperVertices_subset _ m)
    rw [right] at mem inc
    obtain ⟨hs,js,pre⟩ := List.pairwise_append.mp inc
    obtain ⟨_,_,mid⟩ := List.pairwise_append.mp hs
    rcases List.mem_append.mp mem with a|b
    · refine ⟨?_,.inr (pre _ a _ List.mem_cons_self).le⟩
      rcases List.mem_append.mp a with t|t
      · simp at t;rcases t with rfl|rfl <;> simp
      exact .inr (mid g (by simp) _ t).le
    simp at b
    exact ⟨.inr (pre g (by simp) p (by simp [b])).le,by rcases b with rfl|rfl <;> simp⟩
  have hg : h.1 < g.1 := by rw [right] at inc;exact (List.pairwise_cons.mp inc).1 _ List.mem_cons_self
  have jn : j.1 < n.1 := by rw [right] at inc;exact (List.pairwise_cons.mp
    (List.pairwise_append.mp inc).2.1).1 _ List.mem_cons_self
  have ord := upperChain_increasing A.points
  change A.visible.Pairwise _ at ord
  rw [vis] at ord
  obtain ⟨before,_,between⟩ := List.pairwise_append.mp ord
  have gl : g.1 < l.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp before).2).1 _ List.mem_cons_self
  have lj : l.1 < j.1 := between l (by simp) j (by simp)
  by_contra! off
  obtain ⟨low,high⟩ := bound q mq
  have west : k.left.1 < l.1 := by
    rcases guard _ vl off.1 with a|a|a|a <;> rw [a] at u ⊢
    · exact hg.trans gl
    · exact gl
    · rcases high with rfl|le
      · rcases (bound _ vr).2 with t|t <;> grind
      exact (u.not_ge le).elim
    grind
  have east : l.1 < k.right.1 := by
    rcases guard _ vr off.2 with a|a|a|a <;> rw [a] at v ⊢
    · grind
    · rcases low with rfl|le
      · rcases (bound _ vl).1 with t|t <;> grind
      exact (v.not_ge le).elim
    · exact lj
    exact lj.trans jn
  have inside : l ∈ A.left.toFinset := by simp [left]
  have top : l ∈ upperVertices A.points := mem_upperChain.mp (by change l ∈ A.visible;simp [vis])
  have sub := upperClosure_mono (show A.right.toFinset ⊆ A.points from Finset.subset_union_right)
  have above : k.height l.1 < l.2 :=
    upperVertex_strictly_above_chord top (sub vl.1) (sub vr.1) west east
  have on := (convex_upperClosure A.right.toFinset).segment_subset vl.1 vr.1
    (chord_graph k.ordered ⟨west.le,east.le⟩)
  exact above.not_ge ((safe l (subset_upperClosure _ inside) _ on rfl le_rfl).elim
    (fun m => m.le) And.left)

end DCH.Unified.Merger.SpineFront
