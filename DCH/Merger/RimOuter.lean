module

public import DCH.Merger.RimLow
import Mathlib.Tactic

/-! Appending and prepending low exterior vertices preserves
the actual order of the public list, including on an empty chain. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

theorem canonical {ps : List Point} (ord : ps.Pairwise fun x y => x.1<y.1)
    (f : ∀z,z∈ps ↔ z∈upperVertices S) : UpperChain S=ps := by
  have nd {xs : List Point} (h : xs.Pairwise (fun x y => x.1<y.1)) : xs.Nodup :=
    h.imp (fun a eq => a.ne (congrArg Prod.fst eq))
  have perm := (List.perm_ext_iff_of_nodup (nd (upperChain_increasing S)) (nd ord)).mpr
    (fun z => mem_upperChain.trans (f z).symm)
  exact perm.eq_of_pairwise (fun _ _ _ _ h k => (h.asymm k).elim) (upperChain_increasing S) ord

theorem Low.add (h : Low R p) (sub : S⊆R) (out : p∉upperClosure S) (q : Point) :
    q∈upperVertices (insert p S : Finset Point) ↔ q=p ∨ q∈upperVertices S := by
  constructor
  · intro m
    rcases Finset.mem_insert.mp (upperVertices_subset _ m) with eq|mq
    · exact Or.inl eq
    exact Or.inr (upperVertex_persists (upperClosure_mono
      (show (↑S : Set Point)⊆ ↑(insert p S : Finset Point) from Finset.subset_insert ..)) m mq)
  · rintro (rfl|m)
    · have ne : q∉S := fun hq => out (subset_upperClosure _ hq)
      apply (upperVertex_iff_erase (Finset.mem_insert_self q S)).mpr
      rwa [Finset.erase_insert ne]
    · exact h.retain S sub m

theorem Low.pre (h : Low R p) (sub : S⊆R) (before : ∀q∈S,p.1<q.1) :
    UpperChain (insert p S : Finset Point)=p::UpperChain S := by
  have out : p∉upperClosure S := by
    intro m
    obtain ⟨q,mq,le⟩ := (closure_iff_roof.mp m).1.1
    exact (before q (upperVertices_subset _ (mem_upperChain.mp mq))).not_ge le
  apply canonical
  · exact List.pairwise_cons.mpr ⟨fun _ m => before _ (upperVertices_subset _ (mem_upperChain.mp m)),
      upperChain_increasing S⟩
  intro q
  rw [h.add sub out,List.mem_cons,mem_upperChain]

theorem Low.post (h : Low R p) (sub : S⊆R) (after : ∀q∈S,q.1<p.1) :
    UpperChain (insert p S : Finset Point)=UpperChain S++[p] := by
  have out : p∉upperClosure S := by
    intro m
    obtain ⟨q,mq,le⟩ := (closure_iff_roof.mp m).1.2
    exact (after q (upperVertices_subset _ (mem_upperChain.mp mq))).not_ge le
  apply canonical
  · refine List.pairwise_append.mpr ⟨upperChain_increasing S,by simp,?_⟩
    intro u mu v mv
    obtain rfl := List.mem_singleton.mp mv
    exact after _ (upperVertices_subset _ (mem_upperChain.mp mu))
  intro q
  rw [h.add sub out,List.mem_append,List.mem_singleton,mem_upperChain,or_comm]

end Rim

end DCH.Merger
