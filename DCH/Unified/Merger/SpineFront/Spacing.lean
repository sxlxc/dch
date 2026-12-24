module
public import DCH.Unified.Merger.SpineFront.Five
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
variable {S T : Finset Point} {a b c d e l r : Point}

private theorem above (edge : Adjacent (upperVertices S) l r)
    (west : a ∈ upperVertices (S ∪ T : Finset Point))
    (east : e ∈ upperVertices (S ∪ T : Finset Point))
    (ma : a ∈ T) (me : e ∈ T)
    (lo : l.1 < a.1) (lt : a.1 < e.1) (hi : e.1 < r.1) :
    ∀ x ∈ Icc a.1 e.1, roof (UpperChain S) x < roof (UpperChain T) x := by
  have sub := upperClosure_mono (show S ⊆ S ∪ T from Finset.subset_union_left)
  have u := upperVertex_strictly_above_chord west (sub edge.1.1) (sub edge.2.1.1) lo (lt.trans hi)
  have v := upperVertex_strictly_above_chord east (sub edge.1.1) (sub edge.2.1.1) (lo.trans lt) hi
  have right : edgeHeight a e e.1 = e.2 := by
    unfold edgeHeight edgeSlope
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')];ring
  rw [←right] at v
  intro x hx
  rw [edge_roof edge ⟨lo.le.trans hx.1,hx.2.trans hi.le⟩]
  have m := (convex_upperClosure T).segment_subset (subset_upperClosure _ ma)
    (subset_upperClosure _ me) (chord_graph lt hx)
  apply lt_of_lt_of_le _ (closure_iff_roof.mp m).2
  change edgeHeight l r x < edgeHeight a e x
  unfold edgeHeight at u v ⊢
  rcases le_total (edgeSlope l r) (edgeSlope a e) with le|le
  · linarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hx.1)]
  linarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hx.2)]

private theorem no_marks
    (all : ∀ p ∈ S, p ∈ upperVertices (S ∪ T : Finset Point))
    (sep : Disjoint S T) (q : PointCertificate S T ∅) : False := by
  have m := upperVertices_subset _ q.rays.vertex
  apply (upperVertex_iff_erase (Finset.mem_union_left T m)).mp (all _ m)
  have sub : T ⊆ (S ∪ T).erase q.origin := fun _ h => Finset.mem_erase.mpr
    ⟨fun eq => Finset.disjoint_left.mp sep m (eq ▸ h),Finset.mem_union_right _ h⟩
  exact upperClosure_mono sub (interior_subset q.inside).1

theorem spacing_contradiction {τ : Params} {ss us : List SiteData} {L : Finset Shortcut}
    (spacing : ArchiveSpacing τ S T ∅ ss)
    (pair : History.Pair τ S T ∅ L ss us)
    (cover : Rim.Covers S T a.1 e.1)
    (all : ∀ p ∈ S, p ∈ upperVertices (S ∪ T : Finset Point))
    (edge : Adjacent (upperVertices S) l r)
    (west : a ∈ upperVertices (S ∪ T : Finset Point))
    (east : e ∈ upperVertices (S ∪ T : Finset Point))
    (mem : ∀ p ∈ [a,b,c,d,e], p ∈ upperVertices T)
    (lo : l.1 < a.1) (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1)
    (de : d.1 < e.1) (hi : e.1 < r.1) : False := by
  obtain ⟨Q,X,_,hits,space⟩ := spacing
  obtain ⟨i,j,il,jr⟩ := cover
  have strict := above edge west east (upperVertices_subset _ (mem a (by simp)))
    (upperVertices_subset _ (mem e (by simp))) lo (ab.trans (bc.trans (cd.trans de))) hi
  have clipped (p) (m : p ∈ [a,b,c,d,e]) : p ∈ ClippedChain T ∅ := by
    simpa [ClippedChain,upperVertices,clippedRegion] using mem p m
  have zone : Icc a.1 e.1 ⊆ forwardZone S T ∅ := by
    have eq : upperClosure (discretize T ∅) = upperClosure T := by
      rw [discretize_exact];simp [clippedRegion]
    intro x hx
    change _ ≤ roof (UpperChain (discretize T ∅)) x
    rw [chain_eq_closure eq];exact (strict x hx).le
  obtain ⟨z,m,pos⟩ := space a (clipped _ (by simp)) b (clipped _ (by simp))
    c (clipped _ (by simp)) d (clipped _ (by simp)) e (clipped _ (by simp)) ab bc cd de zone
    ⟨_,Finset.mem_union_right _ (hits i),il⟩ ⟨_,Finset.mem_union_right _ (hits j),jr⟩
  rcases Finset.mem_union.mp m with mark|hit
  · rcases Finset.mem_union.mp mark with u|u <;>
      obtain ⟨q,_⟩ := Finset.mem_image.mp u <;> exact no_marks all pair.strip.dis q
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hit
  exact (strict _ pos).ne (Seeding.common pair.strip q (pair.range q))

end DCH.Unified.Merger.SpineFront
