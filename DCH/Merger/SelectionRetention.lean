module

public import DCH.Merger.IndexedPacketRepair
import Mathlib.Tactic

/-! Recover the input-phase selection marks from the actual output. Every
logged selected pivot occurs at a new stored endpoint. Any former selected
endpoint that is still strictly inside the facing hull likewise appears
on an incident positive-width output band. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T V U : Finset Point} {H G : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Old" => SiteEnd S V G
local notation "B" => SiteBand S T H

theorem fuse_origins (F : List B) : siteOrigins (SiteBand.fuse F)=siteOrigins F := by
  ext z
  simp only [mem_siteOrigins,SiteBand.fuse_normal]

theorem ResumeRun.tiling {W : EdgeWindows S U} {p q : PointCertificate S V G} {s : PayloadState S} {a b F}
    (run : ResumeRun (T:=T) (H:=H) W s (p:=p) (q:=q) a b F) (rows : SliceRows p.origin q.origin s.rows)
    (model : RoofSite S T U H p.origin.1 q.origin.1) : SiteBand.Tiling U p.origin.1 q.origin.1 F := by
  cases run with
  | retained c d ep eq run => exact ep ▸ eq ▸ run.tiling (by simpa only [SiteEnd.point,←ep,←eq] using model)
  | reopened missing o t cl l r =>
    have same : t.point=(s.rows.get o.i o.bound).p := by cases cl with | inside _ eq => exact eq | inverted => rfl
    have mem : s.rows.get o.i o.bound∈s.rows.items := by rw [←s.rows.atIndex]; apply List.getElem_mem
    obtain ⟨low,high⟩ := rows.contained _ mem
    have lc := l.certificate (by rw [Former.point_eq,same]; exact model.restrict le_rfl high)
    have rc := r.certificate (by rw [Former.point_eq,same]; exact model.restrict low le_rfl)
    simpa only [Former.point_eq] using lc.append rc

theorem StoredCellRun.tiling {W : EdgeWindows S U} {p q : Old} {cell : StoredCell p q} {a b F}
    (run : StoredCellRun (T:=T) (H:=H) W cell a b F) (model : RoofSite S T U H p.point.1 q.point.1) :
    SiteBand.Tiling U p.point.1 q.point.1 F := by
  cases run with
  | suspended p q s rows gap colors a b r => exact r.tiling rows model
  | opened p q s rows edge ord a b r => simpa only [a.point,b.point] using r.certificate (by rwa [a.point,b.point])

theorem boundary_origin {l r : ℝ} {F : List B} (tile : SiteBand.Tiling U l r F) (width : l<r)
    {z : Point} (vertex : z∈upperVertices S) (inside : z∈interior (upperClosure U)) (atBound : z.1=l ∨ z.1=r) :
    z∈siteOrigins F := by
  have rng : z.1∈Icc l r := by rcases atBound with eq|eq <;> rw [eq] <;> exact ⟨by order,by order⟩
  obtain ⟨b,mem,sound,lo,hi,range⟩ := tile.locate width rng
  have endpoint : z.1=b.lo ∨ z.1=b.hi := atBound.elim (fun h => .inl (le_antisymm (h ▸ lo) range.1)) (fun h => .inr (le_antisymm range.2 (h ▸ hi)))
  have avoid (e : EdgeEquality S T H) : z.1≠e.point.1 := e.no_vertex vertex
  have strict : roof (UpperChain S) z.1<roof (UpperChain U) z.1 := (RoofSite.vertex_height vertex).symm.trans_lt (interior_iff_roof.mp inside).2
  cases b with
  | ordinary b =>
    cases b with
    | inverted e f => exact (endpoint.elim (avoid e) (avoid f)).elim
    | normal p q =>
      apply mem_siteOrigins.mpr
      have select (a : End) (x : z.1=a.point.1) : ∃ c∈a.names, c.origin=z := by
        cases a with
        | equality e => exact (avoid e x).elim
        | selected c => exact ⟨c,List.mem_singleton_self _,upperVertex_x_injective c.rays.vertex vertex x.symm⟩
      rcases endpoint with left|right
      · obtain ⟨c,hc,eq⟩ := select p left
        exact ⟨p,q,c,mem,List.mem_append_left _ hc,eq⟩
      · obtain ⟨c,hc,eq⟩ := select q right
        exact ⟨p,q,c,mem,List.mem_append_right _ hc,eq⟩
  | reversed a b =>
    have no (a : ReverseEnd S T H) (check : a.Checked U) (eq : z.1=a.column) : False := by
      cases a with
      | equality e => exact avoid e eq
      | cut x => exact (eq ▸ strict).asymm check
    exact (endpoint.elim (no a sound.1) (no b sound.2.1)).elim

namespace Historical
variable {table : CandidateTable S}

theorem CellCost.kept {W : EdgeWindows S U} {p q : Old} {c : Cell table p q} {a b F z es} {step : Step (T:=T) (H:=H) W c a b F}
    (cost : CellCost W step z es) : PhaseEvent.selections es ⊆ siteOrigins F := by
  cases cost with | forward => assumption | reverse => simp [PhaseEvent.selections]

theorem Account.kept {W : EdgeWindows S U} {p q : Old} {s : Sites table p q} {a arr F z es} {pass : Pass (T:=T) (H:=H) W s a arr F}
    (cost : Account W pass z es) : PhaseEvent.selections es ⊆ siteOrigins F := by
  induction cost with
  | done => simp [PhaseEvent.selections]
  | step arr a b comp r g ex _ ih => rw [selected_events_append,siteOrigins_append]; exact Finset.union_subset_union ex.kept ih

theorem at_vertex {p : Old} {z : Point} (mem : z∈selectionsAt p) : z∈upperVertices S := by
  cases p with
  | equality => cases mem
  | selected c => exact (Finset.mem_singleton.mp mem) ▸ c.rays.vertex

theorem Cell.names {p q : Old} (c : Cell table p q) : siteOrigins [c.band]=selectionsAt p∪selectionsAt q := by
  cases c with
  | forward p q _ _ _ => cases p <;> cases q <;> simp [siteOrigins,Cell.band,SiteBand.names,SiteEnd.names,selectionsAt]
  | reverse => simp [siteOrigins,Cell.band,SiteBand.names,selectionsAt]

theorem Sites.from_bands {p q : Old} (s : Sites table p q) : selectionsAt p∪siteOrigins s.bands=s.selected := by
  induction s with
  | done => simp [Sites.bands,Sites.selected,siteOrigins]
  | @step p q r c s ih =>
    change selectionsAt p∪siteOrigins ([c.band]++s.bands)=selectionsAt p∪s.selected
    rw [siteOrigins_append,c.names,←ih]; ext z; simp

theorem Sites.nonempty_origins {p q : Old} (s : Sites table p q) (width : p.point.1<q.point.1) : siteOrigins s.bands=s.selected := by
  cases s with
  | done => exact (width.ne rfl).elim
  | @step p q r c tail =>
    change siteOrigins ([c.band]++tail.bands)=selectionsAt p∪tail.selected
    rw [siteOrigins_append,c.names,←tail.from_bands,Finset.union_assoc]

theorem Step.retains {W : EdgeWindows S U} {p q : Old} {cell : Cell table p q} {a b F}
    (run : Step (T:=T) (H:=H) W cell a b F) (model : RoofSite S T U H p.point.1 q.point.1)
    {z : Point} (was : z∈siteOrigins [cell.band]) (inside : z∈interior (upperClosure U)) : z∈siteOrigins F := by
  rw [cell.names] at was
  cases run with
  | forward p q cell sound width a b sub =>
    have tile := sub.tiling model
    rcases Finset.mem_union.mp was with l|r
    · exact boundary_origin tile width (at_vertex l) inside (.inl (at_column l))
    · exact boundary_origin tile width (at_vertex r) inside (.inr (at_column r))
  | reverse => simp [selectionsAt] at was

theorem Pass.retains {W : EdgeWindows S U} {p q : Old} {s : Sites table p q} {a arr F}
    (run : Pass (T:=T) (H:=H) W s a arr F) (model : RoofSite S T U H p.point.1 q.point.1)
    {z : Point} (was : z∈siteOrigins s.bands) (inside : z∈interior (upperClosure U)) : z∈siteOrigins F := by
  induction run with
  | done => exact was
  | @step head back p q r c tail arr a b comp first rest ih =>
    change z∈siteOrigins ([c.band]++tail.bands) at was
    rw [siteOrigins_append] at was ⊢
    rcases Finset.mem_union.mp was with left|right
    · exact Finset.mem_union_left _ (first.retains (model.restrict le_rfl tail.order) left inside)
    · exact Finset.mem_union_right _ (ih (model.restrict c.width.le le_rfl) right)

end Historical
end DCH.Merger
