module

public import DCH.JoinDelete.Traversal
import Mathlib.Tactic

/-! Extracting propagated records by a sequence of actual bottom-up removals.
The record being moved may be live. Newly surfaced marked records below
the extractor are purged by the same algorithm as a public deletion. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

/-- Each step produces a cleaned root report before the next moved point
is removed. The extracted records are precisely the requested list. -/
inductive BatchMove {σ} (ops : Operations σ) (live : Point → Bool) :
    TraversalState σ → List Point → TraversalState σ → Prop
  | nil : BatchMove ops live s [] s
  | cons {s : TraversalState σ}
      (raw : physicalRun ops live s.tree.height s p t fresh)
      (flush : CleanRun (physicalRun ops live s.tree.height) live t fresh [] u acc v d g)
      (result : CleanRemoval live s.store u.store p)
      (rest : BatchMove ops live u ps z) : BatchMove ops live s (p::ps) z

private theorem survived {live S T p q} (rem : Removal live S T p)
    (old : q ∈ vertexFinset S) (ne : q ≠ p) : q ∈ vertexFinset T :=
  visible_in_child rem.subset
    (rem.preserve q (upperVertices_subset _ (mem_vertexFinset.mp old)) ne (.inr old)) old

/-- The batch pays also for all fresh vertices at its final root. This
reserve covers their occurrences in the newly created parent merger. -/
theorem batch_move {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (live : Point → Bool) (s : TraversalState σ) (ok : s.tree.Valid rep)
    (P : List Point) (nd : P.Nodup) (vis : ∀ q ∈ P, q ∈ vertexFinset s.store) :
    ∃ t, BatchMove ops live s P t ∧ t.tree.Valid rep ∧ s.Budget φ C t ∧
      t.store ⊆ s.store ∧ Disjoint t.store P.toFinset ∧
      (∀ q ∈ s.store, q ∉ P → (live q = true ∨ q ∈ vertexFinset s.store) → q ∈ t.store) ∧
      t.energy live + (newlyVisible s.store t.store).length + 5*P.length ≤ s.energy live := by
  induction P generalizing s with
  | nil =>
    have empty : newlyVisible s.store s.store = [] := by simp [newlyVisible]
    exact ⟨s,.nil,ok,le_refl _,Subset.rfl,by simp,fun _ h _ _ => h,by simp [empty]⟩
  | cons p ps ih =>
    have hp := vis p (by simp)
    have nds := List.nodup_cons.mp nd
    obtain ⟨t,u,raw,L,v,d,g,run,flush,vu,del,eqL,alive,budget,cost⟩ :=
      clean_root hs live s ok p (mem_upperChain.mpr (mem_vertexFinset.mp hp))
    have next (q : Point) (hq : q ∈ ps) :=
      survived del (vis q (by simp [hq])) (fun e => nds.1 (e ▸ hq))
    obtain ⟨z,more,vz,bz,sub,dis,keep,charge⟩ := ih u vu nds.2 next
    refine ⟨z,.cons run flush ⟨mem_upperChain.mpr (mem_vertexFinset.mp hp),del,eqL ▸ alive⟩ more,vz,budget.trans bz,sub.trans del.subset,?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro q hq hm
      rcases List.mem_cons.mp (List.mem_toFinset.mp hm) with rfl | hin
      · exact del.absent (sub hq)
      · exact disjoint_left.mp dis hq (List.mem_toFinset.mpr hin)
    · intro q hq hn hor
      have ne : q ≠ p := fun e => hn (by simp [e])
      exact keep q (del.preserve q hq ne hor) (fun h => hn (by simp [h])) (hor.imp_right fun h => survived del h ne)
    · have counts (A B : Finset Point) : (newlyVisible A B).length = (vertexFinset B \ vertexFinset A).card := by
        have nd : (newlyVisible A B).Nodup :=
          ((upperChain_increasing B).imp fun h e => h.ne (congrArg Prod.fst e)).filter _
        have eq : (newlyVisible A B).toFinset = vertexFinset B \ vertexFinset A := by ext q; simp [newlyVisible]
        exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg card eq)
      have included : vertexFinset z.store \ vertexFinset s.store ⊆
          (vertexFinset z.store \ vertexFinset u.store) ∪ (vertexFinset u.store \ vertexFinset s.store) := by
        intro q; simp; tauto
      have le := (card_le_card included).trans (card_union_le ..)
      rw [←counts,←counts,←counts] at le
      rw [←eqL] at le
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

end DCH.JoinDelete
