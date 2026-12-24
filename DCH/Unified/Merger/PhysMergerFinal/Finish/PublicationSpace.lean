module
public import DCH.Unified.Merger.DisjointCoreCreate.ArchiveFinish
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RaisedGeometry
import Mathlib.Tactic

/-! Each ordinary cell ends in its own source or equality column. This bounds the total space independently of how the rows were split. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open DisjointCoreCreate.Archive
open Overlay Seeding
set_option maxHeartbeats 600000

namespace ArchiveBound
variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {p q : SiteEnd S T G} {t : Params} {ss : List SiteData}

theorem cover (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure T))
    (nested : ∀ v, v ∈ upperHull S → v ∈ upperHull T →
      InnerSpan (UpperChain S) v.1 ∧ InnerSpan (UpperChain T) v.1)
    (z : SiteEnd S T G) : z.point ∈ ArchiveSpace.support S T := by
  cases z with
  | selected z =>
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (upperVertices_subset _ z.rays.vertex))
  | equality z =>
    have both := nested _ z.front ((front_unchanged cuts z.inner).mp z.facing)
    have dom (x : ℝ) (m : x ∈ Set.Icc z.point.1 z.point.1) :
        InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x :=
      (Set.mem_Icc.mp m).1.antisymm (Set.mem_Icc.mp m).2 ▸ both
    exact (ArchiveSpace.enclosed (K:=∅) gp dis cuts (by simp) dom).1 _
      ⟨le_rfl,le_rfl⟩

theorem size_block {hs : HeldSites tab p q} (a : aligned t hs ss)
    (all : ∀ z : SiteEnd S T G, z.point ∈ ArchiveSpace.support S T) :
    ss.length ≤ ArchiveSpace.columns (ArchiveSpace.support S T) p.point.1 q.point.1 := by
  induction hs generalizing ss with
  | done =>
    have eq : ss = [] := a
    simp [eq]
  | @step p v q c tail ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      have add := ArchiveSpace.split (ArchiveSpace.support S T) _ _ _ c.order.1.le tail.order
      have pos := ArchiveSpace.occupied (all v) c.order.1
      have rest := ih a.2.2.2
      rw [List.length_cons]
      omega

theorem size_groups {parts : List (HeldSegment T G tab)} {gs : List (List SiteData)}
    (rows : parts.Forall₂ (fun z block => aligned t z.cells block ∧
      SiteBand.Tiling (discretize T G) z.a.point.1 z.b.point.1 (cellBands z.cells)) gs)
    (all : ∀ z : SiteEnd S T G, z.point ∈ ArchiveSpace.support S T)
    (order : (parts.map Seeding.columns).Pairwise (fun p q => p.2 ≤ q.1)) (lo : ℕ)
    (low : ∀ z ∈ parts, lo ≤ beforeCount (ArchiveSpace.support S T) z.a.point.1)
    (cap : lo ≤ (ArchiveSpace.support S T).card) :
    gs.flatten.length + lo ≤ (ArchiveSpace.support S T).card := by
  induction rows generalizing lo with
  | nil => simpa using cap
  | @cons z block parts gs a _ ih =>
    let R := ArchiveSpace.support S T
    have first := low z List.mem_cons_self
    have eq := column_count R z.cells.order
    have size := size_block a.1 all
    have end_ : beforeCount R z.b.point.1 ≤ R.card := Finset.card_filter_le ..
    rw [List.map_cons,List.pairwise_cons] at order
    have later := ih order.2 (beforeCount R z.b.point.1) (fun y m => before_mono R
      (order.1 (Seeding.columns y) (List.mem_map_of_mem (f:=Seeding.columns) m))) end_
    simp only [SiteEnd.point] at size eq
    rw [List.flatten_cons,List.length_append]
    dsimp only [R] at eq end_ later
    omega

theorem ordinary_size {A B : List Point}
    (c : Certified t A B G ss) (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point)) (dis : Disjoint A.toFinset B.toFinset)
    (cuts : ∀ k ∈ G, k.Local (upperClosure A.toFinset) (upperClosure B.toFinset))
    (nested : ∀ v, v ∈ upperHull A.toFinset → v ∈ upperHull B.toFinset →
      InnerSpan (UpperChain A.toFinset) v.1 ∧ InnerSpan (UpperChain B.toFinset) v.1) :
    slots ss ≤ A.length + 6*(A.length+B.length) := by
  have bound := certified_size c legal gp dis
  obtain ⟨_,parts,gs,eq,rfl,rows⟩ := c
  have ord : (parts.map Seeding.columns).Pairwise (fun p q => p.2 ≤ q.1) := by
    rw [eq,show A = UpperChain A.toFinset from legal.1,show B = UpperChain B.toFinset from legal.2]
    exact realBands_order gp dis
  have size := size_groups rows (cover gp dis cuts nested) ord 0 (by simp) (Nat.zero_le _)
  have := ArchiveSpace.support_size A.toFinset B.toFinset
  have left := List.toFinset_card_le A
  have right := List.toFinset_card_le B
  omega

end ArchiveBound
end DCH.Unified.Merger.PhysMergerFinal.Finish
