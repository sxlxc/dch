module
public import DCH.Unified.Merger.SpineCore.ChordFace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Seek
open DCH.Merger DisjointCoreWindow Overlay Historical Set
open scoped Classical
variable {S V : Finset Point} {H L : Finset Shortcut} {τ : PerturbCmp.Params}
  {ss us : List DisjointCore.SiteData} {k : Shortcut} {a u p z : Point} {y : ℝ}

namespace Hidden
variable (h : Hidden V H k a u p z)
include h

theorem strict (F : CutFaces V H k a u p) (pos : y ∈ Ioc F.left.1 p.1) :
    ∃ q ∈ upperClosure V, q.1 = y ∧ k.height y < q.2 := by
  have width := F.high.trans_le h.before
  have hit := chord_graph width (x:=y) ⟨pos.1.le,pos.2⟩
  refine ⟨_,(convex_upperClosure V).segment_subset (mem_clippedRegion.mp F.leftMem).1 h.tip.1 hit,rfl,?_⟩
  change k.height y < edgeHeight F.left p y
  have higher : edgeSlope k.left k.right < edgeSlope F.left p := by
    apply (lt_div_iff₀ (sub_pos.mpr width)).mpr
    have above := h.above

    unfold Shortcut.height at above
    have left := F.leftHeight
    unfold Shortcut.height at left
    linarith
  rw [edgeHeight,F.leftHeight]
  unfold Shortcut.height
  nlinarith [mul_pos (sub_pos.mpr higher) (sub_pos.mpr pos.1)]

theorem lower (F : CutFaces V H k a u p) (P : History.Pair τ S V H L ss us)
    (pos : y ∈ Ioc F.left.1 p.1) (span_ : y ∈ Icc P.e.point.1 P.f.point.1) :
    roof (UpperChain S) y < roof (UpperChain V) y := by
  obtain ⟨q,m,eq,lt⟩ := h.strict F pos
  have pt : (y,roof (UpperChain S) y) ∈ upperClosure S :=
    closure_iff_roof.mpr ⟨Rim.span (P.strip.domains _ span_).1,le_rfl⟩
  have le := P.strip.front k h.mem _ pt _ m eq.symm lt.le
  have hi := (closure_iff_roof.mp m).2
  rw [eq] at hi
  exact (le.elim (fun v => v.le) (fun v => v.1)).trans_lt (lt.trans_le hi)

end Hidden

variable {Q : Finset (PointCertificate S V H)}

theorem edge_count (apart : (Q : Set (PointCertificate S V H)).PairwiseDisjoint PointCertificate.interval)
    (E : SupportedEdge (clippedRegion (upperClosure V) H)) (select : PointCertificate S V H → Prop)
    [DecidablePred select] (left : E.a.1 ≤ y) (inside : ∀ q, select q → y ≤ q.origin.1 ∧ q.origin.1 < E.b.1) :
    (Q.filter select).card ≤ 5 := by
  let hit := Q.filter fun a => a.left ∈ segment ℝ E.a E.b
  let straddle := Q.filter fun a => y ∈ a.interval
  have one : straddle.card ≤ 1 := Finset.card_le_one.mpr fun c mc j mj => by
    by_contra diff
    exact Set.disjoint_left.mp (apart (Finset.mem_filter.mp mc).1 (Finset.mem_filter.mp mj).1 diff)
      (Finset.mem_filter.mp mc).2 (Finset.mem_filter.mp mj).2
  have four : hit.card ≤ 4 := (Nat.le_add_right _ _).trans (atMostFourRayHits E Q apart)
  have sub : Q.filter select ⊆ hit ∪ straddle := by
    intro a ma
    obtain ⟨m,ok⟩ := Finset.mem_filter.mp ma
    obtain ⟨lo,hi⟩ := inside a ok
    rcases le_or_gt a.left.1 y with le|lt
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,le,lo.trans a.origin_mem.2⟩)
    have pos : a.left.1 ∈ Ioo E.a.1 E.b.1 := ⟨left.trans_lt lt,
      a.origin_mem.1.trans_lt hi⟩
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,E.mem_of_inside_span a.leftExit pos⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add four one))

theorem Hidden.count (h : Hidden V H k a u p z) (F : CutFaces V H k a u p)
    (apart : (Q : Set (PointCertificate S V H)).PairwiseDisjoint PointCertificate.interval)
    (lo : F.left.1 ≤ y) :
    (Q.filter fun a => a.origin.1 ∈ Ioc y p.1).card ≤ 5 :=
  edge_count apart (F.chord h.mem h.before) (fun q => q.origin.1 ∈ Ioc y p.1)
    lo (fun _ hp => ⟨hp.1.le,hp.2.trans_lt F.past⟩)

end DCH.Unified.Merger.SpineCore.Seek
