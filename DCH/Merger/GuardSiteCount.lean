module

public import DCH.Merger.GuardMarkerBudget
public import DCH.Merger.SpliceEqualities
import Mathlib.Tactic

/-! Count the old site records by their actual origins or equality
coordinates. This includes unchanged equalities on the old incident
edges and selected intervals that merely straddle an edit guard. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.GuardIndex
open Set Overlay
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut}
local notation "C" => PointCertificate S V G
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

theorem equality_inj : Function.Injective (EdgeEquality.point : E → Point) := by
  intro e f same
  have h := SiteEnd.column_injective (a₁:=SiteEnd.equality e) (a₂:=SiteEnd.equality f) (congrArg Prod.fst same)
  exact SiteEnd.equality.inj h

theorem four_equalities {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (X : Finset E)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V))
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S) :
    (X.filter fun e => e.point.1∈Ioo l.1 r.1).card≤4 := by
  let C₀ := X.filter fun e => e.point.1∈Ioo l.1 r.1
  have le := edit.old_left_link left
  have ri := edit.old_right_link right
  obtain ⟨A,na,coverA⟩ := edge_frontier_two gp dis le
  obtain ⟨B,nb,coverB⟩ := edge_frontier_two gp dis ri
  have sub : C₀.image EdgeEquality.point⊆A∪B := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    have pos := (Finset.mem_filter.mp he).2
    have old := (front_unchanged cuts e.inner).mp e.facing
    have interior := Historical.inner_between le.1.1 ri.2.1.1 pos
    rcases le_total e.point.1 v.old.1 with before|after
    · exact Finset.mem_union_left _ (coverA _ e.front (SpliceView.on_incident le ⟨pos.1.le,before⟩ interior old))
    · exact Finset.mem_union_right _ (coverB _ e.front (SpliceView.on_incident ri ⟨after,pos.2.le⟩ interior old))
  change C₀.card≤4
  rw [←Finset.card_image_of_injective C₀ equality_inj]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by omega))

theorem near_ends (d : Bool) {Q : Finset C} {X : Finset E} {p : End} {x : ℝ}
    (near : Nearest d Q X p x) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    ((ends Q X).filter (fun z => key d z.point.1∈Ioo (key d p.point.1) (key d x))).card≤2 := by
  let edge := face d p
  let coinc := X.filter fun e => e.point.1=edge.1
  let hits := Q.filter fun c => x∈c.interval
  have singleQ : hits.card≤1 := Finset.card_le_one.mpr (fun c hc j hj => by
    by_contra diff
    exact Set.disjoint_left.mp (apart (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hj).1 diff)
      (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hj).2)
  have singleE : coinc.card≤1 := Finset.card_le_one.mpr (fun a ha b hb => by
    have eq := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    exact equality_inj (Prod.ext eq (a.height.trans ((congrArg (roof (UpperChain S)) eq).trans b.height.symm))))
  have sub : (ends Q X).filter (fun z => key d z.point.1∈Ioo (key d p.point.1) (key d x)) ⊆
      hits.image .selected∪coinc.image .equality := by
    intro z hz
    obtain ⟨mem,low,hi⟩ := Finset.mem_filter.mp hz
    cases z with
    | selected c =>
      have hc := selected_mem mem
      have past : key d edge.1<key d c.origin.1 := lt_of_not_ge (fun le => by
        cases p with
        | equality e => exact low.not_ge (le.trans_eq (congrArg (fun u : Point => key d u.1) (equality_face d e)))
        | selected a =>
          have inA := (extent d a c.origin.1).mp ⟨(at_origin d a).1.trans low.le,le⟩
          have diff : c≠a := fun eq => low.ne (congrArg (fun j : C => key d j.origin.1) eq.symm)
          exact Set.disjoint_left.mp (apart hc (selected_mem near.1) diff) c.origin_mem inA)
      have reach : key d x<key d (face d (.selected c)).1 := lt_of_not_ge (fun fail =>
        past.not_ge ((at_origin d c).2.trans (near.2.2 _ mem fail)))
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc,(extent d c x).mp ⟨(at_origin d c).1.trans hi.le,reach.le⟩⟩))
    | equality e =>
      have he : e∈X := by simpa [ends] using mem
      have lim := near.2.2 (.equality e) mem ((congrArg (fun u : Point => key d u.1) (equality_face d e)).trans_le hi.le)
      rw [equality_face] at lim
      have same : key d e.point.1=key d edge.1 := lim.antisymm (le_of_not_gt (fun strict => by
        cases p with
        | equality a => exact low.not_ge (strict.le.trans_eq (congrArg (fun u : Point => key d u.1) (equality_face d a)))
        | selected a => exact e.outside_selected a ((strict_extent d a e.point.1).mp ⟨(at_origin d a).1.trans_lt low,strict⟩)))
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,key_inj d same⟩))
  have := Finset.card_union_le (hits.image SiteEnd.selected) (coinc.image SiteEnd.equality)
  have := Finset.card_image_le (s:=hits) (f:=SiteEnd.selected)
  have := Finset.card_image_le (s:=coinc) (f:=SiteEnd.equality)
  have := Finset.card_le_card sub
  omega

theorem thirteen_selected {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (Q : Finset C)
    (sep : (G : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure V)))
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    (Q.filter fun c => c.origin.1∈Icc l.1 r.1).card≤13 := by
  let A := Q.filter fun c => v.InEdit c.left.1 ∨ v.InEdit c.right.1
  let atCol (x : ℝ) := Q.filter fun c => x∈c.interval
  have single (x : ℝ) : (atCol x).card≤1 := Finset.card_le_one.mpr (fun c hc j hj => by
    by_contra diff
    exact Set.disjoint_left.mp (apart (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hj).1 diff)
      (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hj).2)
  have eleven : A.card≤11 := edit.touched_ray_bound sep Q apart
  have sub : (Q.filter fun c => c.origin.1∈Icc l.1 r.1)⊆A∪atCol l.1∪atCol r.1 := by
    intro c hc
    obtain ⟨mem,range⟩ := Finset.mem_filter.mp hc
    by_cases near : l.1∈c.interval
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,near⟩))
    by_cases far : r.1∈c.interval
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,far⟩)
    have tight : l.1<c.left.1 := lt_of_not_ge (fun h => near ⟨h,range.1.trans c.origin_mem.2⟩)
    have tight' : c.left.1<r.1 := lt_of_not_ge (fun h => far ⟨c.origin_mem.1.trans range.2,(h.trans c.origin_mem.1).trans c.origin_mem.2⟩)
    have inside : v.InEdit c.left.1 := by
      constructor
      · intro u hu; have eq := Option.some.inj (hu.symm.trans left); exact eq ▸ tight
      · intro u hu; have eq := Option.some.inj (hu.symm.trans right); exact eq ▸ tight'
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,.inl inside⟩))
  have := Finset.card_union_le (A∪atCol l.1) (atCol r.1)
  have := Finset.card_union_le A (atCol l.1)
  have := single l.1; have := single r.1; have := Finset.card_le_card sub
  omega

end DCH.Merger.GuardIndex
