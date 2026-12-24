module

public import DCH.Merger.HistoricalExterior
public import DCH.Merger.StreakGaps
import Mathlib.Tactic

/-! In the old reverse streaks inside the replacement, the edited source
has just its old vertex and its two guards. Disjoint old selected
intervals add at most one straddler on either side of these guards. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical
variable {S T V : Finset Point} {K : Finset Shortcut}
local notation "C" => PointCertificate V S K

theorem Valid.three_vertices {v : SpliceView} (edit : v.Valid V T) {l r z : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (vertex : z∈upperVertices V)
    (within : z.1∈Icc l.1 r.1) : z∈({l,v.old,r} : Finset Point) := by
  have le := edit.old_left_link left
  have re := edit.old_right_link right
  by_cases eq : z.1=l.1
  · simp [upperVertex_x_injective vertex le.1 eq]
  have ge := le.2.2.2 z vertex (lt_of_le_of_ne within.1 (Ne.symm eq))
  by_cases h : z.1=v.old.1
  · simp [upperVertex_x_injective vertex re.1 h]
  have end_ := re.2.2.2 z vertex (lt_of_le_of_ne ge (Ne.symm h))
  simp [upperVertex_x_injective vertex re.2.1 (within.2.antisymm end_)]

def touching (Q : Finset C) (l r : ℝ) : Finset C :=
  Q.filter (fun c => ∃ x∈Icc l r, x∈c.interval)

theorem Valid.five_owners {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (Q : Finset C)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    (touching Q l.1 r.1).card≤5 := by
  let middle := Q.filter (fun c => c.origin.1∈Icc l.1 r.1)
  let atCol := fun x : ℝ => Q.filter (fun c => x∈c.interval)
  have single (x : ℝ) : (atCol x).card≤1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd
    by_contra diff
    obtain ⟨cm,ch⟩ := Finset.mem_filter.mp hc
    obtain ⟨dm,dh⟩ := Finset.mem_filter.mp hd
    exact Set.disjoint_left.mp (apart cm dm diff) ch dh
  have inj : (middle.image PointCertificate.origin).card=middle.card := Finset.card_image_of_injOn (by
    intro c hc d hd same
    by_contra diff
    exact PointCertificate.distinct_x apart (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 diff (congrArg Prod.fst same))
  have source : middle.image PointCertificate.origin ⊆ {l,v.old,r} := by
    rintro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    exact edit.three_vertices left right c.rays.vertex (Finset.mem_filter.mp hc).2
  have bound : ({l,v.old,r} : Finset Point).card≤3 := by
    have := Finset.card_insert_le l ({v.old,r} : Finset Point)
    have := Finset.card_insert_le v.old ({r} : Finset Point)
    simp only [Finset.card_singleton] at *; omega
  have sub : touching Q l.1 r.1 ⊆ middle∪atCol l.1∪atCol r.1 := by
    intro c hc
    obtain ⟨mem,x,range,hit⟩ := Finset.mem_filter.mp hc
    by_cases ll : c.origin.1<l.1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,c.origin_mem.1.trans ll.le,range.1.trans hit.2⟩))
    by_cases rr : r.1<c.origin.1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,hit.1.trans range.2,rr.le.trans c.origin_mem.2⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,le_of_not_gt ll,le_of_not_gt rr⟩))
  have count := Finset.card_le_card sub
  have := Finset.card_le_card source
  have := Finset.card_union_le (middle∪atCol l.1) (atCol r.1)
  have := Finset.card_union_le middle (atCol l.1)
  have := single l.1; have := single r.1; omega

theorem Valid.ten_exits {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (Q : Finset C)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    ((MarkerGap.selectedMarkers Q).filter fun z => z.1∈Icc l.1 r.1).card≤10 := by
  let R := touching Q l.1 r.1
  have sub : ((MarkerGap.selectedMarkers Q).filter fun z => z.1∈Icc l.1 r.1)⊆MarkerGap.selectedMarkers R := by
    intro z hz
    obtain ⟨m,rng⟩ := Finset.mem_filter.mp hz
    rcases Finset.mem_union.mp m with lft|rgt
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp lft
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc,c.left.1,rng,le_rfl,c.origin_mem.1.trans c.origin_mem.2⟩))
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp rgt
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc,c.right.1,rng,c.origin_mem.1.trans c.origin_mem.2,le_rfl⟩))
  calc
    _ ≤ (MarkerGap.selectedMarkers R).card := Finset.card_le_card sub
    _ ≤ 2*R.card := by
      have := Finset.card_union_le (R.image PointCertificate.left) (R.image PointCertificate.right)
      have := Finset.card_image_le (s:=R) (f:=PointCertificate.left)
      have := Finset.card_image_le (s:=R) (f:=PointCertificate.right)
      unfold MarkerGap.selectedMarkers; omega
    _ ≤ 10 := by have small : R.card≤5 := edit.five_owners left right Q apart; omega

end DCH.Merger.SpliceView
