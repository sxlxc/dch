module

public import DCH.Merger.ReestablishReverseSaved
import Mathlib.Tactic

/-! At a selected replacement neighbor the facing ray can move. A retained
candidate may also have a new ray. Containment of both new certificate
intervals proves precisely the two shrinking-color implications required
by the old protected splitter. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set OracleArray Overlay
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable V}
local notation "Old" => SiteEnd V S G
local notation "New" => SiteEnd T S G
local notation "D" => discretize S G

inductive SameSourceEnd : Old → New → Prop
  | selected (p : PointCertificate V S G) (q : PointCertificate T S G) (same : p.origin=q.origin) : SameSourceEnd (.selected p) (.selected q)
  | equality (p : EdgeEquality V S G) (q : EdgeEquality T S G) (same : p.point=q.point) : SameSourceEnd (.equality p) (.equality q)

theorem SameSourceEnd.point {p : Old} {q : New} (h : SameSourceEnd p q) : p.point=q.point := by cases h <;> assumption

theorem SameSourceEnd.ordered {p q : Old} {p' q' : New} (u : SameSourceEnd p p') (v : SameSourceEnd q q')
    (shrunk : upperClosure T⊆upperClosure V) (ord : p.Ordered q) : p'.Ordered q' := by
  have width := (congrArg Prod.fst u.point).symm.trans_lt (ord.1.trans_eq (congrArg Prod.fst v.point))
  refine ⟨width,?_⟩
  cases u with
  | equality => cases v <;> trivial
  | selected a b ab =>
    cases v with
    | equality => trivial
    | selected c d cd => exact (inner_replace_extents a b ab shrunk).2.trans_lt (ord.2.trans_le (inner_replace_extents c d cd shrunk).1)

theorem SameSourceEnd.test_shrinks {p q : Old} {p' q' : New} (u : SameSourceEnd p p') (v : SameSourceEnd q q')
    (shrunk : upperClosure T⊆upperClosure V) (a : SiteInput V) (b : SiteInput T) (same : a.p=b.p)
    (inside : a.p∈interior (clippedRegion (upperClosure S) G)) :
    (siteRed p'.redExit b → siteRed p.redExit a) ∧ (siteBlue q'.blueExit b → siteBlue q.blueExit a) := by
  obtain ⟨old,oa⟩ := PointCertificate.exists_at a.ray.vertex inside
  obtain ⟨new_,nb⟩ := PointCertificate.exists_at b.ray.vertex (same ▸ inside)
  have od := a.ray.directions_congr old.rays oa.symm
  have nd := b.ray.directions_congr new_.rays nb.symm
  have ext := inner_replace_extents old new_ (oa.trans (same.trans nb.symm)) shrunk
  constructor
  · cases u with
    | equality => simp [SiteEnd.redExit,siteRed]
    | selected c d cd =>
      simp only [SiteEnd.redExit,siteRed,Option.mem_def,Option.some.injEq,exists_eq_left']
      intro yes
      have hit : rightShadowTest new_.rays d.right := by simpa only [rightShadowTest,←nb,nd.1] using yes
      have was := (rightTest_iff c old).mpr (ext.1.trans (((rightTest_iff d new_).mp hit).trans (inner_replace_extents c d cd shrunk).2))
      simpa only [rightShadowTest,←oa,od.1] using was
  · cases v with
    | equality => simp [SiteEnd.blueExit,siteBlue]
    | selected c d cd =>
      simp only [SiteEnd.blueExit,siteBlue,Option.mem_def,Option.some.injEq,exists_eq_left']
      intro yes
      have hit : leftShadowTest new_.rays d.left := by simpa only [leftShadowTest,←nb,nd.2] using yes
      have was := (leftTest_iff old c).mpr ((inner_replace_extents c d cd shrunk).1.trans (((leftTest_iff new_ d).mp hit).trans ext.2))
      simpa only [leftShadowTest,←oa,od.2] using was

theorem anchor_inside {p q : Old} (arc : Archived tab p q) (model : RoofSite V S D G p.point.1 q.point.1)
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S) (cuts : ∀ h∈G, h.Local (upperClosure V) (upperClosure S))
    {z : Point} (zv : z∈upperVertices V) (range : z.1∈Icc p.point.1 q.point.1) : z∈interior (clippedRegion (upperClosure S) G) := by
  have edge (e : Old) (same : z.1=e.point.1) : z∈interior (clippedRegion (upperClosure S) G) := by
    cases e with
    | equality a => exact (a.no_vertex zv same).elim
    | selected a => exact (upperVertex_x_injective zv a.rays.vertex same) ▸ a.inside
  rcases range.1.eq_or_lt with eq|lt
  · exact edge p eq.symm
  rcases range.2.eq_or_lt with eq|gt
  · exact edge q eq
  have sound : (Band.normal p q).Sound D := ⟨SiteEnd.covered_gap p q arc.valid.2.1 (arc.valid.1.search_covered arc.valid.2.2.1 arc.valid.2.2.2),arc.bandSound model⟩
  exact (clipped_classification cuts zv.1).2.mpr (former_interior sound gp dis z zv ⟨lt,gt⟩)

end DCH.Merger.Historical
