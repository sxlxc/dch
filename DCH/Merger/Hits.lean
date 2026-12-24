module

public import DCH.Merger.Exit
import Mathlib.Tactic

/-! Bound the incidences disturbing one edge in a certificate (§4.7).
An extent is owned by its selected origin. Its two ray occurrences count
separately, even when their positions coincide on a vertical line. -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

/-- The geometric witness at a selected inner vertex. -/
structure PointCertificate (S T : Finset Point) (H : Finset Shortcut) where
  origin : Point
  rays : VertexRays S origin
  inside : origin ∈ interior (clippedRegion (upperClosure T) H)
  leftTime : ℝ
  rightTime : ℝ
  leftPos : 0 < leftTime
  rightPos : 0 < rightTime
  leftExit : rays.leftPoint leftTime ∈ frontier (clippedRegion (upperClosure T) H)
  rightExit : rays.rightPoint rightTime ∈ frontier (clippedRegion (upperClosure T) H)

namespace PointCertificate
variable {S T : Finset Point} {H : Finset Shortcut}
abbrev left (c : PointCertificate S T H) := c.rays.leftPoint c.leftTime
abbrev right (c : PointCertificate S T H) := c.rays.rightPoint c.rightTime
def interval (c : PointCertificate S T H) := Icc c.left.1 c.right.1

theorem extent_eq (c : PointCertificate S T H) : PointExtent c.rays (clippedRegion (upperClosure T) H) = c.interval := by
  obtain ⟨a,_,b,_,hl,hl',hr,hr'⟩ := c.rays.exits c.inside
  obtain rfl := (hl' _ c.leftPos.le).mp c.leftExit
  obtain rfl := (hr' _ c.rightPos.le).mp c.rightExit
  exact c.rays.extent_eq_Icc c.inside c.leftPos.le c.rightPos.le hl hr

theorem origin_mem (c : PointCertificate S T H) : c.origin.1 ∈ c.interval := by
  rw [← c.extent_eq]
  exact Or.inl rfl

theorem distinct_x {Q : Finset (PointCertificate S T H)}
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval) {c d : PointCertificate S T H}
    (hc : c ∈ Q) (hd' : d ∈ Q) (hne : c ≠ d) : c.origin.1 ≠ d.origin.1 :=
  fun he => Set.disjoint_left.mp (hd hc hd' hne) c.origin_mem (he.symm ▸ d.origin_mem)

private theorem origin_below {m k : ℝ}
    (hs : ∀ q ∈ clippedRegion (upperClosure T) H, q.2 ≤ m*q.1+k)
    (c : PointCertificate S T H) : c.origin.2 < m*c.origin.1+k := by
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp c.inside)
  have hnear : (c.origin.1, c.origin.2+ε/2) ∈ Metric.ball c.origin ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp [abs_of_pos he,he]
  have hh := hs _ (hb hnear)
  dsimp at hh
  linarith

/-- A support line cannot contain the outward-facing hits from two ordered
selected vertices. Their incident supports bound them by the extension of
the chord through the origins on opposite sides. -/
private theorem no_outward_hits {m k : ℝ}
    (hs : ∀ q ∈ clippedRegion (upperClosure T) H, q.2 ≤ m*q.1+k)
    (c d : PointCertificate S T H) (hcd : c.origin.1 < d.origin.1)
    (hl : c.left.2 = m*c.left.1+k) (hr : d.right.2 = m*d.right.1+k) : False := by
  have ho := origin_below hs c
  have ho' := origin_below hs d
  have hR := c.rays.rightEdge
  have hL := d.rays.leftEdge
  have hdS := upperVertices_subset _ d.rays.vertex
  have hcS := upperVertices_subset _ c.rays.vertex
  cases h₁ : c.rays.toRight with
  | none =>
    rw [h₁] at hR
    exact hcd.not_ge (hR _ hdS)
  | some u =>
    rw [h₁] at hR
    cases h₂ : d.rays.toLeft with
    | none =>
      rw [h₂] at hL
      exact hcd.not_ge (hL _ hcS)
    | some v =>
      rw [h₂] at hL
      have hu := (dual_le_right hcd u).mp (hR.2 _ hdS)
      have hv := (dual_le_left hcd v).mp (hL.2 _ hcS)
      have hlope : u < m := by
        by_contra! hh
        have hpos := c.leftPos
        simp [left,VertexRays.leftPoint,h₁] at hl
        nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hh)]
      have hrope : m < v := by
        by_contra! hh
        have hpos := d.rightPos
        simp [right,VertexRays.rightPoint,h₂] at hr
        nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hh)]
      linarith

theorem one_partial {u v : ℝ} (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint interval) :
    (Q.filter fun c => c.left.1 ∈ Icc u v ∧ c.right.1 ∉ Icc u v).card ≤ 1 ∧
    (Q.filter fun c => c.left.1 ∉ Icc u v ∧ c.right.1 ∈ Icc u v).card ≤ 1 := by
  have partialRight (c : PointCertificate S T H) (hl : c.left.1 ∈ Icc u v)
      (hr : c.right.1 ∉ Icc u v) : v ∈ c.interval := by
    obtain ⟨h₁,h₂⟩ := c.origin_mem
    have ⟨_,_⟩ := hl
    change ¬(_ ≤ _ ∧ _ ≤ _) at hr
    exact ⟨hl.2,by linarith [show v < c.right.1 from lt_of_not_ge (fun h => hr ⟨hl.1.trans (h₁.trans h₂),h⟩)]⟩
  have partialLeft (c : PointCertificate S T H) (hl : c.left.1 ∉ Icc u v)
      (hr : c.right.1 ∈ Icc u v) : u ∈ c.interval := by
    obtain ⟨h₁,h₂⟩ := c.origin_mem
    exact ⟨(lt_of_not_ge (fun h => hl ⟨h,(h₁.trans h₂).trans hr.2⟩)).le,hr.1⟩
  constructor <;> apply Finset.card_le_one.mpr <;> intro c hc d hd' <;> by_contra hne <;>
    obtain ⟨hc,hal,har⟩ := Finset.mem_filter.mp hc <;> obtain ⟨hd',hbl,hbr⟩ := Finset.mem_filter.mp hd'
  · exact Set.disjoint_left.mp (hd hc hd' hne) (partialRight c hal har) (partialRight d hbl hbr)
  · exact Set.disjoint_left.mp (hd hc hd' hne) (partialLeft c hal har) (partialLeft d hbl hbr)

end PointCertificate

/-- A nonvertical edge of a convex downward-closed region is described by
its supporting line and two contact endpoints. -/
structure SupportedEdge (B : Set Point) where
  a : Point
  b : Point
  slope : ℝ
  intercept : ℝ
  ordered : a.1 < b.1
  leftMem : a ∈ B
  rightMem : b ∈ B
  leftEq : a.2 = slope*a.1 + intercept
  rightEq : b.2 = slope*b.1 + intercept
  supports : ∀ p ∈ B, p.2 ≤ slope*p.1 + intercept

namespace SupportedEdge

theorem graph_mem {B : Set Point} (e : SupportedEdge B) (hc : Convex ℝ B)
    {x : ℝ} (hx : x ∈ Icc e.a.1 e.b.1) : (x,e.slope*x+e.intercept) ∈ segment ℝ e.a e.b ∧
    (x,e.slope*x+e.intercept) ∈ B := by
  let a := (e.b.1-x)/(e.b.1-e.a.1)
  let b := (x-e.a.1)/(e.b.1-e.a.1)
  have den := sub_pos.mpr e.ordered
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) den.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.1) den.le
  have hab : a+b = 1 := by dsimp [a,b]; field_simp; ring
  have h₁ : a*e.a.1+b*e.b.1 = x := by dsimp [a,b]; field_simp; ring
  have h₂ : a*e.a.2+b*e.b.2 = e.slope*x+e.intercept := by
    rw [e.leftEq,e.rightEq,←h₁]
    linear_combination e.intercept * hab
  have hs : (x,e.slope*x+e.intercept) ∈ segment ℝ e.a e.b := ⟨a,b,ha,hb,hab,Prod.ext h₁ h₂⟩
  exact ⟨hs, hc.segment_subset e.leftMem e.rightMem hs⟩

theorem graph_of_frontier {T : Finset Point} {H : Finset Shortcut}
    (e : SupportedEdge (clippedRegion (upperClosure T) H)) {q : Point}
    (hq : q ∈ frontier (clippedRegion (upperClosure T) H))
    (hx : q.1 ∈ Ioo e.a.1 e.b.1) : q.2 = e.slope*q.1+e.intercept := by
  let B := clippedRegion (upperClosure T) H
  have hc := convex_clippedRegion (convex_upperClosure T) H
  have hd : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter (fun h => isClosed_iInter (fun _ => h.halfplane_closed)))
  have hqB : q ∈ B := hd.closure_eq ▸ hq.1
  apply le_antisymm (e.supports q hqB)
  by_contra! hl
  let V := {p : Point | e.a.1 < p.1 ∧ p.1 < e.b.1 ∧ p.2 < e.slope*p.1+e.intercept}
  have hopen : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd (by fun_prop)))
  apply hq.2
  apply mem_interior.mpr
  refine ⟨V, ?_, hopen, hx.1, hx.2, hl⟩
  rintro p ⟨hp₁,hp₂,hp₃⟩
  exact clipped_below (e.graph_mem hc ⟨hp₁.le,hp₂.le⟩).2 rfl hp₃.le

end SupportedEdge

/-- Paper Lemma 13. The two selected members at the extremes of the list of
hit occurrences may have their other exit on a different edge. An intervening
exit projects strictly between the two extreme abscissas and is on the edge.
This also covers hits at the corners without an additional genericity condition. -/
theorem atMostFourRayHits {S T : Finset Point} {H : Finset Shortcut}
    (e : SupportedEdge (clippedRegion (upperClosure T) H))
    (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint PointCertificate.interval) :
    (Q.filter fun c => c.left ∈ segment ℝ e.a e.b).card +
    (Q.filter fun c => c.right ∈ segment ℝ e.a e.b).card ≤ 4 := by
  let L := Q.filter (fun c => c.left ∈ segment ℝ e.a e.b)
  let R := Q.filter (fun c => c.right ∈ segment ℝ e.a e.b)
  have segmentFacts (p : Point) (hp : p ∈ segment ℝ e.a e.b) :
      p.1 ∈ Icc e.a.1 e.b.1 ∧ p.2 = e.slope*p.1+e.intercept := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
    change (_ ≤ a*e.a.1+b*e.b.1 ∧ a*e.a.1+b*e.b.1 ≤ _) ∧
      a*e.a.2+b*e.b.2 = e.slope*(a*e.a.1+b*e.b.1)+e.intercept
    constructor
    · constructor
      · nlinarith [mul_nonneg hb (sub_nonneg.mpr e.ordered.le),congrArg (· * e.a.1) hab]
      · nlinarith [mul_nonneg ha (sub_nonneg.mpr e.ordered.le),congrArg (· * e.b.1) hab]
    · rw [e.leftEq,e.rightEq]
      linear_combination e.intercept*hab
  have midHit (p : Point) (hf : p ∈ frontier (clippedRegion (upperClosure T) H))
      (hx : p.1 ∈ Ioo e.a.1 e.b.1) : p ∈ segment ℝ e.a e.b := by
    have he := e.graph_of_frontier hf hx
    obtain ⟨hm,_⟩ := e.graph_mem (convex_clippedRegion (convex_upperClosure T) H) ⟨hx.1.le,hx.2.le⟩
    exact (show (p.1,e.slope*p.1+e.intercept) = p from Prod.ext rfl he.symm) ▸ hm
  have disjSeq {c d : PointCertificate S T H} (hc : c ∈ Q) (hd' : d ∈ Q) (hx : c.origin.1 < d.origin.1) :
      c.right.1 < d.left.1 := by
    by_contra! he
    have hn : c ≠ d := fun hh => hx.ne (congrArg (fun z => z.origin.1) hh)
    let t := max c.left.1 d.left.1
    exact Set.disjoint_left.mp (hd hc hd' hn) (show t ∈ c.interval from
      ⟨le_max_left ..,max_le (c.origin_mem.1.trans c.origin_mem.2) he⟩) (show t ∈ d.interval from
      ⟨le_max_right ..,max_le ((c.origin_mem.1.trans hx.le).trans d.origin_mem.2)
        (d.origin_mem.1.trans d.origin_mem.2)⟩)
  have both : (L ∩ R).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd'
    obtain ⟨cl,cr⟩ := Finset.mem_inter.mp hc
    obtain ⟨dl,dr⟩ := Finset.mem_inter.mp hd'
    obtain ⟨hc,hcl⟩ := Finset.mem_filter.mp cl
    obtain ⟨hd',hdl⟩ := Finset.mem_filter.mp dl
    by_contra hn
    rcases (PointCertificate.distinct_x hd hc hd' hn).lt_or_gt with h | h
    · exact PointCertificate.no_outward_hits e.supports c d h
        (segmentFacts _ hcl).2 (segmentFacts _ (Finset.mem_filter.mp dr).2).2
    · exact PointCertificate.no_outward_hits e.supports d c h
        (segmentFacts _ hdl).2 (segmentFacts _ (Finset.mem_filter.mp cr).2).2
  have rightOnly (c d : PointCertificate S T H) (hc : c ∈ R \ L) (hd' : d ∈ R \ L)
      (hx : c.origin.1 < d.origin.1) : False := by
    obtain ⟨hc,hcn⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨hd',hdn⟩ := Finset.mem_sdiff.mp hd'
    obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
    obtain ⟨hd',hd''⟩ := Finset.mem_filter.mp hd'
    have hdif := disjSeq hc hd' hx
    have hl := ((segmentFacts _ hc').1.1.trans_lt hdif)
    have hr : d.left.1 < e.b.1 := by
      rcases lt_or_eq_of_le ((d.origin_mem.1.trans d.origin_mem.2).trans (segmentFacts _ hd'').1.2) with hr | he
      · exact hr
      · have heq := le_antisymm (d.origin_mem.1.trans d.origin_mem.2)
            (he ▸ (segmentFacts _ hd'').1.2)
        have ho : d.left.1 = d.origin.1 := le_antisymm d.origin_mem.1 (d.origin_mem.2.trans heq.ge)
        have ho' : d.right.1 = d.origin.1 := heq.symm.trans ho
        have hrVert : d.rays.toRight = none := by
          cases h : d.rays.toRight with
          | none => rfl
          | some k =>
            simp [PointCertificate.left,VertexRays.leftPoint,h] at ho
            linarith [d.leftPos]
        have hlVert : d.rays.toLeft = none := by
          cases h : d.rays.toLeft with
          | none => rfl
          | some k =>
            simp [PointCertificate.right,VertexRays.rightPoint,h] at ho'
            linarith [d.rightPos]
        have heL := d.rays.leftEdge
        rw [hlVert] at heL
        exact False.elim (hx.not_ge (heL _ (upperVertices_subset _ c.rays.vertex)))
    exact hdn (Finset.mem_filter.mpr ⟨hd',midHit _ d.leftExit ⟨hl,hr⟩⟩)
  have leftOnly (c d : PointCertificate S T H) (hc : c ∈ L \ R) (hd' : d ∈ L \ R)
      (hx : c.origin.1 < d.origin.1) : False := by
    obtain ⟨hc,hcn⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨hd',_⟩ := Finset.mem_sdiff.mp hd'
    obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
    obtain ⟨hd',hd''⟩ := Finset.mem_filter.mp hd'
    have hdif := disjSeq hc hd' hx
    have hr := hdif.trans_le (segmentFacts _ hd'').1.2
    have hl : e.a.1 < c.right.1 := by
      have ge := (segmentFacts _ hc').1.1.trans (c.origin_mem.1.trans c.origin_mem.2)
      apply lt_of_le_of_ne ge
      intro he
      have ho : c.left.1 = c.origin.1 := le_antisymm c.origin_mem.1
        (c.origin_mem.2.trans (he ▸ (segmentFacts _ hc').1.1))
      have hh := c.rays.rightEdge
      cases h : c.rays.toRight with
      | none =>
        rw [h] at hh
        exact hx.not_ge (hh _ (upperVertices_subset _ d.rays.vertex))
      | some k =>
        simp [PointCertificate.left,VertexRays.leftPoint,h] at ho
        linarith [c.leftPos]
    exact hcn (Finset.mem_filter.mpr ⟨hc,midHit _ c.rightExit ⟨hl,hr⟩⟩)
  have one (A : Finset (PointCertificate S T H)) (hs : A ⊆ Q)
      (ho : ∀ c d, d ∈ A → c ∈ A → c.origin.1 < d.origin.1 → False) : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd'
    by_contra hn
    rcases (PointCertificate.distinct_x hd (hs hc) (hs hd') hn).lt_or_gt with h | h
    · exact ho c d hd' hc h
    · exact ho d c hc hd' h
  have oneR := one (R \ L) (fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1)
    (fun c d hd' hc => rightOnly c d hc hd')
  have oneL := one (L \ R) (fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1)
    (fun c d hd' hc => leftOnly c d hc hd')
  have lenL := Finset.card_sdiff_add_card_inter L R
  have lenR := Finset.card_sdiff_add_card_inter R L
  rw [Finset.inter_comm R L] at lenR
  change L.card+R.card ≤ 4
  omega

/-- Vertical end rays have at most two occurrences: all hits at this
abscissa must belong to the same selected interval. -/
theorem verticalRayHits {S T : Finset Point} {H : Finset Shortcut}
    (Q : Finset (PointCertificate S T H))
    (hd : (↑Q : Set (PointCertificate S T H)).PairwiseDisjoint PointCertificate.interval)
    (x : ℝ) : (Q.filter (fun c => c.left.1 = x)).card +
      (Q.filter (fun c => c.right.1 = x)).card ≤ 2 := by
  let F := Q.filter fun c => x ∈ c.interval
  have hf : F.card ≤ 1 := Finset.card_le_one.mpr (by
    intro c hc d hd'
    obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
    obtain ⟨hd',hd''⟩ := Finset.mem_filter.mp hd'
    by_contra hne
    exact Set.disjoint_left.mp (hd hc hd' hne) hc' hd'')
  have hl (c : PointCertificate S T H) : c.left.1 ∈ c.interval :=
    ⟨le_rfl,c.origin_mem.1.trans c.origin_mem.2⟩
  have hr (c : PointCertificate S T H) : c.right.1 ∈ c.interval :=
    ⟨c.origin_mem.1.trans c.origin_mem.2,le_rfl⟩
  have lsub : Q.filter (fun c => c.left.1 = x) ⊆ F := by
    intro c hc
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hc, he ▸ hl c⟩
  have rsub : Q.filter (fun c => c.right.1 = x) ⊆ F := by
    intro c hc
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hc, he ▸ hr c⟩
  exact (Nat.add_le_add (Finset.card_le_card lsub) (Finset.card_le_card rsub)).trans (by omega)

end DCH
