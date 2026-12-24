module
public import DCH.Unified.Merger.TwoPhaseEngine.LaneCoverage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open Set GuardIndex
variable {S V : Finset Point} {H : Finset Shortcut} {d : Bool} {x center : ℝ}
  {Q : Finset (PointCertificate S V H)} {X : Finset (EdgeEquality S V H)}
  {p : SiteEnd S V H}

def projectX (z : Point) : Point := (z.1,0)

/-- Count distinct abscissas. An equality at the facing exit consumes
the same column as the exit. The only other possible column is the
back of the unique selected interval straddling the splice endpoint. -/
theorem wing_markers (ch : Choice d Q X x center p)
    (apart : (Q : Set (PointCertificate S V H)).PairwiseDisjoint PointCertificate.interval) :
    (((fields Q X).image projectX).filter fun z =>
      GuardIndex.key d z.1 ∈ Ioo (GuardIndex.key d p.point.1) (GuardIndex.key d x)).card ≤ 2 := by
  rcases ch.guardCase with near|le
  · let edge := face d p
    let hits := Q.filter fun c => x ∈ c.interval
    have one : hits.card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ma b mb
      by_contra diff
      exact Set.disjoint_left.mp (apart (Finset.mem_filter.mp ma).1 (Finset.mem_filter.mp mb).1 diff)
        (Finset.mem_filter.mp ma).2 (Finset.mem_filter.mp mb).2)
    let other := fun c : PointCertificate S V H => projectX (back d c)
    apply le_trans _ (show ({projectX edge} ∪ hits.image other).card ≤ 2 from
      (Finset.card_union_le _ _).trans (by
        rw [Finset.card_singleton];exact Nat.add_le_add_left (Finset.card_image_le.trans one) 1))
    apply Finset.card_le_card
    intro z mz
    obtain ⟨img,lo,hi⟩ := Finset.mem_filter.mp mz
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp img
    change GuardIndex.key d p.point.1 < GuardIndex.key d z.1 at lo
    change GuardIndex.key d z.1 < GuardIndex.key d x at hi
    by_cases eq : GuardIndex.key d z.1 = GuardIndex.key d edge.1
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Prod.ext (key_inj d eq) rfl))
    rcases mem_fields d hz with ⟨c,hc,marker⟩|⟨e,he,rfl⟩
    · rcases lt_or_gt_of_ne eq with lt|gt
      · cases p with
        | equality e =>
          exact (lo.not_ge (lt.le.trans_eq (congrArg (fun u : Point => GuardIndex.key d u.1)
            (equality_face d e)))).elim
        | selected a =>
          have inside := (extent d a z.1).mp ⟨(at_origin d a).1.trans_lt lo |>.le,lt.le⟩
          have same : c = a := by
            by_contra diff
            apply Set.disjoint_left.mp (apart hc (selected_mem near.1) diff) _ inside
            rcases marker with rfl|rfl
            · exact at_face d c
            exact at_back d c
          subst c
          rcases marker with rfl|rfl
          · exact (lt_irrefl _ lt).elim
          exact (lo.not_ge (at_origin d a).1).elim
      rcases marker with rfl|rfl
      · exact (gt.not_ge (near.2.2 _ (sel_end hc) hi.le)).elim
      have rev : GuardIndex.key d x < GuardIndex.key d (face d (.selected c)).1 :=
        lt_of_not_ge fun le => gt.not_ge (((at_origin d c).1.trans (at_origin d c).2).trans
          (near.2.2 _ (sel_end hc) le))
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨c,Finset.mem_filter.mpr ⟨hc,(extent d c x).mp ⟨hi.le,rev.le⟩⟩,rfl⟩)
    have le := near.2.2 _ (eq_end he) (by rw [equality_face];exact hi.le)
    rw [equality_face] at le
    have lt := lt_of_le_of_ne le eq
    cases p with
    | equality a =>
      rw [equality_face] at lt
      exact (lo.asymm lt).elim
    | selected a =>
      exact (e.outside_selected a ((strict_extent d a e.point.1).mp
        ⟨(at_origin d a).1.trans_lt lo,lt⟩)).elim
  simp [Ioo_eq_empty_of_le le]

end DCH.Unified.Merger.TwoPhaseEngine
