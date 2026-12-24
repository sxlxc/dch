module

public import DCH.Merger.TieShrink
public import DCH.Merger.Machine.SoloGeometry
import Mathlib.Tactic

/-! A genuine replacement removes one occurrence and introduces no occurrence of an old exposed vertex. These facts follow from input legality and shrinking, including at either endpoint. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

structure Cut (I : Inputs) (d : Bool) (p : Point) (L pre post : List Point) : Prop where
  old : I.side d=pre++p::post
  left : p∉pre
  right : p∉post
  after : (I.replace d p L).side d=pre++L++post
  fresh : ∀q∈L,q∉I.side d

theorem split (valid : I.Legal) (edit : LegalReplace I d p L) (gone : p∉L) :
    ∃pre post,Cut I d p L pre post := by
  obtain ⟨pre,post,old⟩ := List.append_of_mem edit.present
  have inc := (BaseChain.of_canonical (valid.side_canonical d)).increasing
  rw [old] at inc
  have left : p∉pre := fun h => ((List.pairwise_append.mp inc).2.2 p h p List.mem_cons_self).false
  have right : p∉post := fun h => ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 p h).false
  have after := (Solo.side_after I d p L).trans ((congrArg (splice p L) old).trans (splice_at _ _ _ _ left))
  have next := (BaseChain.of_canonical (edit.result.side_canonical d)).increasing
  rw [after] at next
  have nd : (pre++L++post).Nodup := next.imp (fun lt e => lt.ne (congrArg Prod.fst e))
  refine ⟨pre,post,old,left,right,after,?_⟩
  intro q h m
  rw [old] at m
  rcases List.mem_append.mp m with past|tail
  · exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 q past q h rfl
  rcases List.mem_cons.mp tail with rfl|last
  · exact gone h
  · exact (List.nodup_append.mp nd).2.2 q (List.mem_append_right _ h) q last rfl

theorem erased (valid : I.Legal) (edit : LegalReplace I d p L) (gone : p∉L) :
    p∉(I.replace d p L).side d := by
  obtain ⟨pre,post,cut⟩ := split valid edit gone
  rw [cut.after]
  simp [cut.left,cut.right,gone]

theorem inserted (valid : I.Legal) (edit : LegalReplace I d p L) (gone : p∉L) (m : q∈L) :
    q∈(I.replace d p L).side d := by
  obtain ⟨pre,post,cut⟩ := split valid edit gone
  rw [cut.after]
  exact List.mem_append_left _ (List.mem_append_right _ m)

theorem existed (edit : LegalReplace I d p L) (shown : q∈I.visible)
    (m : q∈(I.replace d p L).side d) : q∈I.side d := by
  have sub : (I.side d).toFinset⊆I.points := fun _ h => side_in (List.mem_toFinset.mp h)
  have part := edit.shrinking (subset_upperClosure _ (List.mem_toFinset.mpr m))
  have vertex : q∈upperVertices (I.side d).toFinset :=
    inter_extremePoints_subset_extremePoints_of_subset (upperClosure_mono sub)
      ⟨part,mem_upperChain.mp shown⟩
  exact List.mem_toFinset.mp (upperVertices_subset _ vertex)

theorem holds (edit : LegalReplace I d p L) (shown : q∈I.visible) (ne : q≠p) (g : Bool) :
    q∈(I.replace d p L).side g ↔ q∈I.side g := by
  by_cases eq : g=d
  · subst g
    refine ⟨existed edit shown,fun m => ?_⟩
    rw [Solo.side_after]
    exact mem_splice_of_ne m ne
  have other : g=(!d) := by cases d <;> cases g <;> simp_all
  rw [other,Solo.other_after]

end DCH.Merger.Tie
