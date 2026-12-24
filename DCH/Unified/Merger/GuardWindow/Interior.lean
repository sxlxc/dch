module

public import DCH.Unified.Merger.GuardWindow.Guards
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Budget
open Set Overlay Historical GuardIndex
variable {S V T : Finset Point} {G : Finset Shortcut} {v : SpliceView}
local notation "Cert" => PointCertificate S V G
local notation "Eqn" => EdgeEquality S V G
local notation "End" => SiteEnd S V G
variable {Q : Finset (PointCertificate S V G)} {X : Finset (EdgeEquality S V G)}

/-- Include vertical end rays when either neighboring vertex is absent. -/
theorem contacts (edit : v.Valid V T) (X : Finset Eqn)
    (cuts : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure V))
    (gp : GeneralPosition (V ∪ S : Finset Point)) (dis : Disjoint V S) :
    (X.filter fun e => v.InEdit e.point.1).card ≤ 4 := by
  have ray : ∃ A : Finset Point, A.card ≤ 2 ∧
      ∀ p ∈ upperHull S, p.1 = v.old.1 → p ∈ A := by
    refine ⟨{(v.old.1,roof (UpperChain S) v.old.1)},by simp,fun p hp x => ?_⟩
    exact Finset.mem_singleton.mpr
      (vertical_frontier_one gp dis (upperVertices_subset _ edit.old_vertex) hp x)
  have l : ∃ A : Finset Point, A.card ≤ 2 ∧ ∀ p ∈ upperHull S, v.onLeft p → p ∈ A := by
    cases h : v.leftEnd with
    | none => simpa [SpliceView.onLeft,h] using ray
    | some a => simpa [SpliceView.onLeft,h] using edge_frontier_two gp dis (edit.old_left_link h)
  have r : ∃ A : Finset Point, A.card ≤ 2 ∧ ∀ p ∈ upperHull S, v.onRight p → p ∈ A := by
    cases h : v.rightEnd with
    | none => simpa [SpliceView.onRight,h] using ray
    | some a => simpa [SpliceView.onRight,h] using edge_frontier_two gp dis (edit.old_right_link h)
  obtain ⟨A,ca,ma⟩ := l
  obtain ⟨B,cb,mb⟩ := r
  let E := X.filter fun e => v.InEdit e.point.1
  have sub : E.image EdgeEquality.point ⊆ A ∪ B := by
    intro z hz
    obtain ⟨e,m,rfl⟩ := Finset.mem_image.mp hz
    have old := (front_unchanged cuts e.inner).mp e.facing
    have mem : e.point ∈ upperClosure V := (isClosed_upperClosure V).closure_eq ▸ old.1
    apply Finset.mem_union.mpr
    apply Or.imp (ma _ e.front) (mb _ e.front)
    rcases edit.incident_column mem (Finset.mem_filter.mp m).2 with
        ⟨a,h,w,i⟩|⟨a,h,w,i⟩|⟨side,x⟩
    · exact .inl (by simpa [SpliceView.onLeft,h] using
        SpliceView.on_incident (edit.old_left_link h) w i old)
    · exact .inr (by simpa [SpliceView.onRight,h] using
        SpliceView.on_incident (edit.old_right_link h) w i old)
    exact side.imp (fun h => by simpa [SpliceView.onLeft,h] using x)
      (fun h => by simpa [SpliceView.onRight,h] using x)
  rw [← Finset.card_image_of_injective E equality_inj]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by omega))

/-- An origin strictly inside with no inside left exit must straddle
the left anchor. Pairwise disjointness allows at most one such origin. -/
theorem selected (edit : v.Valid V T)
    (sep : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (Q : Set Cert).PairwiseDisjoint PointCertificate.interval) :
    (Q.filter fun c => v.InEdit c.origin.1).card ≤ 12 := by
  let A := Q.filter fun c => v.InEdit c.left.1 ∨ v.InEdit c.right.1
  let B := Q.filter fun c => ∃ l ∈ v.leftEnd, l.1 ∈ c.interval
  have one : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,l,hl,lo⟩ := Finset.mem_filter.mp ha
    obtain ⟨mb,r,hr,hi⟩ := Finset.mem_filter.mp hb
    have eq : l = r := Option.some.inj (hl.symm.trans hr)
    subst r
    by_contra ne
    exact Set.disjoint_left.mp (apart ma mb ne) lo hi
  have sub : (Q.filter fun c => v.InEdit c.origin.1) ⊆ A ∪ B := by
    intro c mc
    obtain ⟨m,l,r⟩ := Finset.mem_filter.mp mc
    by_cases hit : ∃ a ∈ v.leftEnd, a.1 ∈ c.interval
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,hit⟩)
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,.inl ⟨?_,?_⟩⟩)
    · exact fun a ha => lt_of_not_ge fun le =>
        hit ⟨a,ha,le,(l a ha).le.trans c.origin_mem.2⟩
    exact fun a ha => c.origin_mem.1.trans_lt (r a ha)
  have count : A.card ≤ 11 := edit.touched_ray_bound sep Q apart
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by omega))

end Budget

end DCH.Unified.Merger.GuardWindow
