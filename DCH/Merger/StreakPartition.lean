module

public import DCH.Merger.StreakGaps
public import DCH.Merger.SiteBoundary
public import DCH.Merger.BoundaryGap
import Mathlib.Tactic

/-! Constructing the geometrical witness in *each* gap of an ordinary
streak, including the first and last gaps and a streak without any selected
origin. An equality strictly between two origins separates their extents. -/

@[expose] public section
noncomputable section
namespace DCH
open Set Merger
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "B" => clippedRegion (upperClosure T) H

theorem PointCertificate.crossing_not_in_extent (c : C) {e : Point}
    (inner : e ∈ upperClosure S) (facing : e ∈ frontier B)
    (column : ∃ z ∈ interior B, z.1 = e.1) (distinct : e.1 ≠ c.origin.1) : e.1 ∉ c.interval := by
  intro mem
  have order := c.origin_mem
  have width : c.left.1 < c.right.1 := lt_of_le_of_ne (order.1.trans order.2) (fun eq =>
    distinct (by obtain ⟨l,r⟩ := mem; change _ ≤ _ ∧ _ ≤ _ at order; linarith))
  have closed : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
  have chord := (convex_clippedRegion (convex_upperClosure T) H).segment_subset
    (closed.closure_eq ▸ c.leftExit.1) (closed.closure_eq ▸ c.rightExit.1) (chord_graph width mem)
  exact (pointChord_clear c width inner mem).not_ge (frontier_top_at_interior_abscissa facing column chord)

theorem PointCertificate.separated_by_equality (c d : C) {e : Point}
    (inner : e ∈ upperClosure S) (facing : e ∈ frontier B)
    (left : c.origin.1 < e.1) (right : e.1 < d.origin.1) : Disjoint c.interval d.interval := by
  have column := interior_abscissa (convex_clippedRegion (convex_upperClosure T) H)
    c.inside d.inside ⟨left.le,right.le⟩
  have strict : c.right.1 < e.1 := lt_of_not_ge fun le => c.crossing_not_in_extent inner facing
    column left.ne' ⟨c.origin_mem.1.trans left.le,le⟩
  have lo := (d.exits_at_equality inner facing).2 right
  exact Set.disjoint_left.mpr fun _ hc hd => strict.not_ge (lo.trans (hd.1.trans hc.2))

namespace Merger.SiteEnd
local notation "End" => SiteEnd S T H

def Inside (a b : End) : Prop :=
  ∀ v ∈ upperVertices S, v.1 ∈ Icc a.point.1 b.point.1 → v ∈ interior B

def Consecutive (Q : Finset C) (a b : End) : Prop :=
  ∀ k ∈ Q, k.origin.1 ≤ a.point.1 ∨ b.point.1 ≤ k.origin.1

theorem gap_witness {Q : Finset C} (maximal : PointCertificate.Maximal Q)
    (a b : End) (ord : a.Ordered b) (inside : a.Inside b) (adj : Consecutive Q a b)
    (left : ∀ c, a = .selected c → c ∈ Q) (right : ∀ c, b = .selected c → c ∈ Q) :
    Nonempty (SlabWitness S T H a.toRight b.toLeft) := by
  cases a with
  | selected p =>
    cases b with
    | selected q =>
      obtain ⟨g⟩ := maximalFamily_ordinaryGap Q maximal p q (left _ rfl) (right _ rfl) ord.1 adj (inside · ·)
      exact ⟨.tangent p q g⟩
    | equality e =>
      have lo : p.origin.1 ≤ e.l.1 := le_of_not_gt fun h =>
        ord.1.not_ge (e.column.2.le.trans (e.edge.2.2.2 _ p.rays.vertex h))
      exact maximalFamily_boundaryRight maximal p e.edge e.along e.facing
        (inside _ e.edge.1 ⟨lo,e.column.1.le⟩) lo (fun d hd =>
          (adj d hd).imp_right fun le => lt_of_le_of_ne le (e.no_vertex d.rays.vertex).symm) e.column.1
  | equality e =>
    cases b with
    | selected p =>
      have hi := e.edge.2.2.2 _ p.rays.vertex (e.column.1.trans ord.1)
      exact maximalFamily_boundaryLeft maximal p e.edge e.along e.facing
        (inside _ e.edge.2.1 ⟨e.column.2.le,hi⟩) hi (fun d hd =>
          (adj d hd).symm.imp_right fun le => lt_of_le_of_ne le (e.no_vertex d.rays.vertex)) e.column.2
    | equality f =>
      by_cases same : (e.l,e.r) = (f.l,f.r)
      · exact ⟨.trivial e.l e.r e.edge e.point f.point e.along (by
          rw [show e.l = f.l from congrArg Prod.fst same,show e.r = f.r from congrArg Prod.snd same]
          exact f.along) e.facing f.facing⟩
      rcases edges_ordered upperVertex_x_injective e.edge f.edge same with before | after
      · have el := e.column.2
        have fr := before.trans_lt f.column.1
        obtain ⟨c,he⟩ := PointCertificate.exists_at e.edge.2.1 (inside _ e.edge.2.1 ⟨el.le,fr.le⟩)
        obtain ⟨d,hd,x,hc,hx⟩ := maximal.2 c
        rcases adj d hd with early | late
        · have dl : d.origin.1 < e.point.1 := lt_of_le_of_ne early (e.no_vertex d.rays.vertex)
          exact (Set.disjoint_left.mp (d.separated_by_equality c e.inner e.facing dl (he ▸ el)) hx hc).elim
        · have dr : f.point.1 < d.origin.1 := lt_of_le_of_ne late (f.no_vertex d.rays.vertex).symm
          exact (Set.disjoint_left.mp (c.separated_by_equality d f.inner f.facing (he ▸ fr) dr) hc hx).elim
      · exact (ord.1.not_ge (f.column.2.le.trans (after.trans e.column.1.le))).elim

theorem gap_order (a b : End) (ord : a.Ordered b) : a.toRight.1 ≤ b.toLeft.1 := by
  cases a with
  | selected p =>
    cases b with
    | selected q => exact ord.2.le
    | equality f => exact (p.exits_at_equality f.inner f.facing).1 ord.1
  | equality e =>
    cases b with
    | selected q => exact (q.exits_at_equality e.inner e.facing).2 ord.1
    | equality f => exact ord.1.le

end Merger.SiteEnd
end DCH
