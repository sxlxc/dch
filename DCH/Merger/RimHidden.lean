module

public import DCH.Merger.RimChoice
import Mathlib.Tactic

/-! The hidden pair lies strictly inside the other chain and does
not change its roof. In particular both side rays terminate below it. -/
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

theorem Between.fresh (g : e.Between f R) : e.Fresh (f.add R) := by
  refine ⟨?_,?_⟩
  · intro p m
    rcases mem.mp m with rfl|rfl|m
    · exact (g.inner.width.trans g.high).ne
    · exact g.low.ne'
    · exact (g.inner.before p m).ne
  · intro p m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact g.inner.width.ne'
    rcases mem.mp m with rfl|rfl|m
    · exact g.high.ne
    · exact (g.low.trans g.inner.width).ne'
    · exact (g.inner.after p m).ne'

theorem Between.innerSpan (g : e.Between f R) (a : f.Around R) (ok : f.Fit R)
    (sub : S⊆R) (p : Point) (hp : p=e.left ∨ p=e.right) : InnerSpan (UpperChain (f.add S)) p.1 := by
  rw [ok.chain sub (a.sub sub)]
  have le : f.left.1<p.1 := hp.elim (fun h => h.symm ▸ g.low) (fun h => h.symm ▸ g.low.trans g.inner.width)
  have ge : p.1<f.right.1 := hp.elim (fun h => h.symm ▸ g.inner.width.trans g.high) (fun h => h.symm ▸ g.high)
  exact ⟨⟨_,by simp [wrap],le⟩,_,by simp [wrap],ge⟩

theorem Between.hidden (g : e.Between f R) (a : f.Around R) (ok : f.Fit R)
    (small : e.Fit (f.add R)) (sub : S⊆R) :
    e.left∈interior (upperClosure (f.add S)) ∧ e.right∈interior (upperClosure (f.add S)) :=
  ⟨small.first.below _ (f.mono sub) (g.innerSpan a ok sub _ (.inl rfl)),
    small.last.below _ ((f.mono sub).trans (Finset.subset_insert ..)) (g.innerSpan a ok sub _ (.inr rfl))⟩

theorem unchanged (one : e.left∈interior (upperClosure S)) (two : e.right∈interior (upperClosure S)) :
    UpperChain (e.add S)=UpperChain S := by
  have le : upperClosure (e.add S) ⊆ upperClosure S := by
    apply upperClosure_min
    intro p m
    rcases mem.mp m with rfl|rfl|m
    · exact interior_subset two
    · exact interior_subset one
    · exact subset_upperClosure _ m
  have eq : upperClosure (e.add S)=upperClosure S :=
    le.antisymm (upperClosure_mono (show (↑S : Set Point)⊆ ↑(e.add S) from e.ext S))
  apply canonical (upperChain_increasing S)
  intro p
  rw [mem_upperChain,upperVertices,upperVertices,eq]

end Ends

end Rim

end DCH.Merger
