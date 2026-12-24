module
public import DCH.Unified.Merger.SpineFront.Spacing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Set Overlay Historical
variable {A : Inputs} {ys : List Point} {τ : Params} {x : Data}

theorem Five.nonempty (shape : Five A ys) (ok : A.Legal)
    (cert : Certificate τ A x) (paired : History.Paired τ A x true) :
    (x.family τ true).Nonempty := by
  by_contra off
  have nil := Finset.not_nonempty_iff_eq_empty.mp off
  have space := (cert.directions false).spaced
  obtain ⟨P⟩ := paired
  change ArchiveSpacing τ A.left.toFinset A.right.toFinset (x.family τ true) _ at space
  have ordered : ArchiveSpacing τ A.left.toFinset A.right.toFinset (x.family τ true)
      (History.plain x false) := by
    obtain ⟨q,t,k,good,gaps⟩ := space
    exact ⟨q,t,k.trans (History.plain_origins τ x false).symm,good,gaps⟩
  rw [nil] at ordered P
  obtain ⟨size,o,l,r,z,h,g,j,n,left,right,vis,cover⟩ := shape
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e, ys = [a,b,c,d,e] := by
    obtain ⟨a,ta,rfl,ha⟩ := List.length_eq_succ_iff.mp size
    obtain ⟨b,tb,rfl,hb⟩ := List.length_eq_succ_iff.mp ha
    obtain ⟨c,tc,rfl,hc⟩ := List.length_eq_succ_iff.mp hb
    obtain ⟨d,td,rfl,hd⟩ := List.length_eq_succ_iff.mp hc
    obtain ⟨e,t,rfl,ht⟩ := List.length_eq_succ_iff.mp hd
    exact ⟨a,b,c,d,e,by rw [List.length_eq_zero_iff.mp ht]⟩
  have adj : Adjacent (upperVertices A.left.toFinset) l r := by
    have ch : BaseChain A.left.toFinset ([o,l] ++ r :: [z]) := by
      rw [show [o,l] ++ r :: [z] = A.left from left.symm]
      exact BaseChain.of_canonical ok.1
    exact (links_valid ch).prev_ok
  have sorted := upperChain_increasing A.points
  change A.visible.Pairwise _ at sorted
  rw [vis] at sorted
  have ord (i j' : ℕ) (a : i < j') (b : j' < 11) :=
    List.pairwise_iff_getElem.mp sorted i j' (a.trans b) b a
  apply spacing_contradiction (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) ordered P
    (cover.weaken (ord 1 3 (by decide) (by decide)).le (ord 7 9 (by decide) (by decide)).le)
    _ adj _ _ _ (ord 2 3 (by decide) (by decide)) (ord 3 4 (by decide) (by decide))
    (ord 4 5 (by decide) (by decide)) (ord 5 6 (by decide) (by decide))
    (ord 6 7 (by decide) (by decide)) (ord 7 8 (by decide) (by decide))
  · intro p m
    change p ∈ upperVertices A.points
    rw [←mem_upperChain,←show A.visible = UpperChain A.points from rfl,vis]
    simp [left] at m
    simp;tauto
  · exact mem_upperChain.mp (show a ∈ A.visible by simp [vis])
  · exact mem_upperChain.mp (show e ∈ A.visible by simp [vis])
  intro p m
  rw [←mem_upperChain,←ok.2,right]
  exact List.mem_append_left _ (List.mem_append_right _ m)

end DCH.Unified.Merger.SpineFront
