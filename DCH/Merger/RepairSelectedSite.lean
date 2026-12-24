module

public import DCH.Merger.ReopenInverted
public import DCH.Merger.InitializeSites
import Mathlib.Tactic

/-! The initial suspended site between two previously selected vertices.
The vertical rank search determines whether each vertex remains selected.
An inversion reopens the existing splitter and dispatches both resulting
open sites, including a trivial split at an old endpoint. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter

variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "A" => UpperChain S
local notation "D" => UpperChain U
local notation "C" => PointCertificate S T H
local notation "IEnd" => InitialEnd S T U H

/-- Classify a vertex by the actual ordinate returned by the array lookup. -/
theorem classifyFormer (p : PointCertificate S V K) (s : ColumnArray D)
    {lo hi : ℝ} (model : RoofSite S T U H lo hi) (range : p.origin.1 ∈ Icc lo hi) (valid : s.Valid p.origin.1) :
    ∃ f : Former p T U H, (f.red = none ↔ (s.vertical p.origin.1).2 < p.origin.2) := by
  have x := s.vertical_x p.origin.1
  have on := s.vertical_on (upperChain_increasing U) valid (model.span range)
  have y := ((graph_roof (upperChain_increasing U) _).mp on).2
  rw [x] at y
  by_cases above : (s.vertical p.origin.1).2 < p.origin.2
  · exact ⟨.inverted (y ▸ above),iff_of_true rfl above⟩
  · have inside := (model.invert_or_select p.rays.vertex range).resolve_right (by
        simpa only [←RoofSite.vertex_height p.rays.vertex,←y] using above)
    obtain ⟨c,eq⟩ := PointCertificate.exists_at p.rays.vertex inside
    exact ⟨.retains c eq.symm,iff_of_false (by simp [Former.red]) above⟩

/-- A re-opened splitter pivot supplies a selected or inverted inner vertex. -/
inductive Classification (v : SiteInput S) : IEnd → Prop
  | inside (c : C) (same : c.origin = v.p) : Classification v (.fixed (.selected c))
  | inverted (higher : roof D v.p.1 < v.p.2) :
      Classification v (.inverted v.p (RoofSite.vertex_height v.ray.vertex) higher)

theorem classifyPivot {lo hi : ℝ} (model : RoofSite S T U H lo hi) (v : SiteInput S) (range : v.p.1 ∈ Icc lo hi) :
    ∃ t : IEnd, Classification v t ∧ t.point = v.p := by
  rcases model.invert_or_select v.ray.vertex range with inside|inv
  · obtain ⟨c,eq⟩ := PointCertificate.exists_at v.ray.vertex inside
    exact ⟨_,.inside c eq,eq⟩
  · exact ⟨_,.inverted (by rwa [RoofSite.vertex_height v.ray.vertex]),rfl⟩

theorem left_compatible {p : PointCertificate S V K} (a : Former p T U H) (v : SiteInput S)
    {t : IEnd} (classification : Classification v t) (ord : p.origin.1 ≤ v.p.1) (uncovered : ¬siteRed a.red v) :
    a.endpoint.Compatible t := by
  cases classification with
  | inverted => cases a <;> trivial
  | inside c eq =>
    cases a with
    | inverted => trivial
    | retains d same =>
      have range : d.origin.1 ≤ c.origin.1 := (congrArg Prod.fst same).symm.le.trans (ord.trans_eq (congrArg Prod.fst eq).symm)
      rcases range.eq_or_lt with he|lt
      · exact .inl he
      · refine .inr ⟨lt,lt_of_not_ge ?_⟩
        intro cmp
        have no := (rightTest_iff d c).mpr cmp
        refine uncovered ⟨d.right,rfl,?_⟩
        simpa only [rightShadowTest,(v.ray.directions_congr c.rays eq.symm).1,←eq] using no

theorem right_compatible {q : PointCertificate S V K} (b : Former q T U H) (v : SiteInput S)
    {t : IEnd} (classification : Classification v t) (ord : v.p.1 ≤ q.origin.1) (uncovered : ¬siteBlue b.blue v) :
    t.Compatible b.endpoint := by
  cases classification with
  | inverted => cases b <;> trivial
  | inside c eq =>
    cases b with
    | inverted => trivial
    | retains d same =>
      have range : c.origin.1 ≤ d.origin.1 := (congrArg Prod.fst eq).le.trans (ord.trans_eq (congrArg Prod.fst same))
      rcases range.eq_or_lt with he|lt
      · exact .inl he
      · refine .inr ⟨lt,lt_of_not_ge ?_⟩
        intro cmp
        have no := (leftTest_iff c d).mpr cmp
        refine uncovered ⟨d.left,rfl,?_⟩
        simpa only [leftShadowTest,(v.ray.directions_congr c.rays eq.symm).2,←eq] using no

theorem still_separate (p q : PointCertificate S V K) (c d : C) (ep : p.origin = c.origin) (eq : q.origin = d.origin)
    (gap : p.right.1 < q.left.1) (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    c.right.1 < d.left.1 := by
  apply lt_of_not_ge
  intro touch
  have test := (replacement_shrinks_tests p c ep shrunk d.rays).1 ((rightTest_iff c d).mpr touch)
  have old : rightShadowTest q.rays p.right := by simpa only [rightShadowTest,(d.rays.directions_congr q.rays eq.symm).1,←eq] using test
  exact gap.not_ge ((rightTest_iff p q).mp old)

/-- The old closed splitter is queried and reused also when both endpoints
survive, rather than starting a new protected search. -/
inductive SelectedRun {read : ℝ → SiteInput S} (W : EdgeWindows S U) {p q : PointCertificate S V K}
    {xs : List ℝ} (s : Closed ℝ xs) (rows : SiteRows read p.origin q.origin xs) :
    Former p T U H → Former q T U H → List (SiteBand S T H) → Prop
  | retained (c d : C) (ec : p.origin = c.origin) (ed : q.origin = d.origin)
      (run : PhaseRun read W (.selected c) (.selected d) xs s bands n) :
      SelectedRun W s rows (.retains c ec) (.retains d ed) (bands.map .ordinary)
  | reopened {a b} (inv : a.red = none ∨ b.blue = none) (cut : Reopened a b s rows)
      (t : IEnd) (classification : Classification (read cut.x) t)
      (left : InitialRun W read a.endpoint t cut.l before) (right : InitialRun W read t b.endpoint cut.r after) :
      SelectedRun W s rows a b (before++after)

theorem repairSelectedSite {read : ℝ → SiteInput S} (W : EdgeWindows S U) (p q : PointCertificate S V K)
    (a : Former p T U H) (b : Former q T U H) {xs : List ℝ} (s : Closed ℝ xs)
    (rows : SiteRows read p.origin q.origin xs) (gap : p.right.1 < q.left.1) (previous : SiteBits read p q xs s.colors)
    (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K)
    (model : RoofSite S T U H p.origin.1 q.origin.1) : ∃ bands, SelectedRun W s rows a b bands := by
  have ord := p.origin_mem.2.trans_lt (gap.trans_le q.origin_mem.1)
  by_cases inv : a.red = none ∨ b.blue = none
  · obtain ⟨cut⟩ := reopenInversion p q a b s rows ord.le gap previous inv shrunk
    let v := read cut.x
    have loc : v.p.1 ∈ Icc p.origin.1 q.origin.1 := cut.key ▸ cut.range
    obtain ⟨t,cl,eq⟩ := classifyPivot model v loc
    have rowsL : SiteRows read a.endpoint.point t.point cut.l.items := by simpa only [a.point_eq,eq] using cut.leftRows
    have rowsR : SiteRows read t.point b.endpoint.point cut.r.items := by simpa only [b.point_eq,eq] using cut.rightRows
    obtain ⟨left,lrun⟩ := repairInitial W a.endpoint t cut.l rowsL (by simpa only [a.point_eq,eq] using loc.1)
      (left_compatible a v cl loc.1 cut.free.1) (by rw [a.point_eq,eq]; exact model.restrict le_rfl loc.2)
    obtain ⟨right,rrun⟩ := repairInitial W t b.endpoint cut.r rowsR (by simpa only [b.point_eq,eq] using loc.2)
      (right_compatible b v cl loc.2 cut.free.2) (by rw [b.point_eq,eq]; exact model.restrict loc.1 le_rfl)
    exact ⟨_,.reopened inv cut t cl lrun rrun⟩
  · cases a with
    | inverted => simp [Former.red] at inv
    | retains c ec =>
      cases b with
      | inverted => simp [Former.blue] at inv
      | retains d ed =>
        have separate := still_separate p q c d ec ed gap shrunk
        have rows' : SiteRows read (SiteEnd.selected c).point (SiteEnd.selected d).point xs := by simpa only [SiteEnd.point,←ec,←ed] using rows
        obtain ⟨col,bits⟩ := SiteEnd.bits_exist (.selected c) (.selected d) rows'
        have h := freshHistory (U := U) p q (.retains c ec) (.retains d ed) previous bits shrunk
        obtain ⟨out,n,run⟩ := refinePhase W (.selected c) (.selected d) xs s rows'
          (.inr ⟨(congrArg Prod.fst ec).symm ▸ (congrArg Prod.fst ed).symm ▸ ord,separate⟩)
          (by simpa only [SiteEnd.point,←ec,←ed] using model) col bits h
        exact ⟨_,.retained c d ec ed run⟩

end DCH.Merger
