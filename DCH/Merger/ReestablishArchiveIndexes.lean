module

public import DCH.Merger.ReestablishArchiveSeparation
public import DCH.Merger.HistoricalShape
import Mathlib.Tactic

/-! The two returned record families support geometric lookup on the
working domain. Interior crossings have an opposite-direction record,
and every stored opposite crossing names a forward equality. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "F" => EdgeEquality S T G
local notation "R" => EdgeEquality T S K
local notation "End" => SiteEnd S T G
local notation "U" => discretize T G

theorem Opposite.crossing_iff {bs : List (SiteBand S T G)} (prior : Opposite (K:=K) tab bs) (c : R) : c∈prior.crossings ↔ SiteEnd.equality c∈prior.ends := by
  rw [prior.record_index]; simp [GuardIndex.ends]

namespace Historical

private theorem Cell.handles_at {p q : End} (cell : Cell table p q) (e : F) (found : e∈cell.band.handles) : SiteEnd.equality e=p ∨ SiteEnd.equality e=q := by
  cases cell with
  | forward p q archive sound width => cases p <;> cases q <;> simp_all [Cell.band,SiteBand.handles,Band.endpoints]
  | reverse a b width sign => simpa [Cell.band,SiteBand.handles,ReverseEnd.handles] using found

theorem Sites.indexed_handle {a b : End} (s : Sites table a b) (e : F) (found : e∈s.bands.flatMap SiteBand.handles) : e∈s.equalities := by
  have get {a b : End} (s : Sites table a b) (found : e∈s.bands.flatMap SiteBand.handles) : SiteEnd.equality e∈a::s.records := by
    induction s with
    | done => cases found
    | @step a b c cell tail ih =>
      rcases List.mem_append.mp (show e∈cell.band.handles++tail.bands.flatMap SiteBand.handles from found) with here|later
      · rcases cell.handles_at e here with eq|eq
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl eq)))
      · exact List.mem_cons_of_mem _ (ih later)
  have record := (s.index _).mpr (get s found)
  simpa [GuardIndex.ends] using record

theorem Sites.front_index {a b : End} (s : Sites table a b) (model : RoofSite S T U G a.point.1 b.point.1) (width : a.point.1<b.point.1)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T) (cuts : ∀ k∈G,k.Local (upperClosure S) (upperClosure T))
    (dom : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) {z : Point} (inSlab : z.1∈Icc a.point.1 b.point.1) :
    z∈s.equalities.image EdgeEquality.point ↔ z∈upperHull S ∧ z∈upperHull T := by
  constructor
  · rintro mem
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨e.front,(front_unchanged cuts e.inner).mp e.facing⟩
  · intro both
    obtain ⟨e,found,rfl⟩ := (s.tiling.exact_equalities model width cuts gp dis dom inSlab).mpr both
    exact Finset.mem_image_of_mem _ (s.indexed_handle e found)

theorem Sites.reverse_markers {a b : End} (s : Sites table a b) (prior : Opposite (K:=K) tab s.bands)
    (model : RoofSite S T U G a.point.1 b.point.1) (cuts : ∀ k∈G,k.Local (upperClosure S) (upperClosure T)) (rev : ∀ k∈K,k.Local (upperClosure T) (upperClosure S))
    (dom : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x) :
    ∀ z∈fields prior.selections prior.crossings, z∈MarkerGap.selectedMarkers prior.selections ∨ ∃ e : F, e.point=z := by
  intro z marked
  rcases Finset.mem_union.mp marked with selected|cross
  · exact .inl selected
  · obtain ⟨e,present,rfl⟩ := Finset.mem_image.mp cross
    have loc := s.reverse_range prior ((prior.crossing_iff e).mp present)
    exact .inr (e.exchange rev cuts model loc (dom _ loc))

private theorem original_le {a b x : ℝ} (s : RoofSite S T U G a b) (inside : x∈Icc a b) (covered : roof (UpperChain S) x≤roof (UpperChain U) x) :
    roof (UpperChain S) x≤roof (UpperChain T) x := by
  have m : (x,roof (UpperChain S) x)∈upperClosure U := closure_iff_roof.mpr ⟨s.span inside,covered⟩
  rw [s.clipped] at m
  exact (closure_iff_roof.mp (mem_clippedRegion.mp m).1).2

theorem Sites.inner_crossing {a b : End} (s : Sites table a b) (prior : Opposite (K:=K) tab s.bands)
    (model : RoofSite S T U G a.point.1 b.point.1) (cuts : ∀ k∈G,k.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (dom : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (e : F) (inside : e.point.1∈Ioo a.point.1 b.point.1) : e.point∈prior.crossings.image EdgeEquality.point := by
  have front := (front_unchanged cuts e.inner).mp e.facing
  induction s with
  | done => exact (inside.1.asymm inside.2).elim
  | @step p m q cell tail ih =>
    have col := dom _ (Ioo_subset_Icc_self inside)
    have eval_ := (model.frontier_height e.facing (Ioo_subset_Icc_self inside)).symm.trans e.height
    have w := cell.width
    rcases lt_trichotomy e.point.1 m.point.1 with before|at_|after
    · have pos : e.point.1∈Ioo p.point.1 m.point.1 := ⟨inside.1,before⟩
      cases cell with
      | forward a b _ sound _ =>
        exact (no_interior_meeting gp dis (fun x range => original_le model ⟨range.1,range.2.trans tail.order⟩ (sound.2 x range)) pos col.1 col.2 e.front front).elim
      | reverse _ _ _ neg => exact ((neg _ pos).ne eval_).elim
    · have same (f : F) (eq : f.point.1=m.point.1) : f.point=e.point :=
        Prod.ext (eq.trans at_.symm) (f.height.trans ((congrArg (roof (UpperChain S)) (eq.trans at_.symm)).trans e.height.symm))
      cases cell with
      | reverse i j w neg =>
        cases prior with | reverse _ _ u z begin stop cells rest =>
        exact Finset.mem_image.mpr ⟨z,(Opposite.crossing_iff _ z).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)),stop.trans (same j rfl)⟩
      | forward p m _ sound _ =>
        cases prior with | forward _ _ rest =>
        cases tail with
        | done => exact (at_.not_lt inside.2).elim
        | @step _ k _ next later =>
          cases next with
          | reverse i j w neg =>
            cases rest with | reverse _ _ u z begin stop cells rest =>
            exact Finset.mem_image.mpr ⟨u,(Opposite.crossing_iff _ u).mpr (Finset.mem_insert_self ..),begin.trans (same i rfl)⟩
          | forward m k _ nextSound nextWidth =>
            have region (x : ℝ) (range : x∈Icc p.point.1 k.point.1) : roof (UpperChain S) x≤roof (UpperChain T) x := by
              apply original_le model ⟨range.1,range.2.trans later.order⟩
              rcases le_or_gt x m.point.1 with le|gt
              · exact sound.2 _ ⟨range.1,le⟩
              · exact nextSound.2 _ ⟨gt.le,range.2⟩
            exact (no_interior_meeting gp dis region ⟨inside.1,at_.trans_lt nextWidth⟩ col.1 col.2 e.front front).elim
    · have step := ih (model:=model.restrict w.le le_rfl) (dom:=fun x m => dom x ⟨w.le.trans m.1,m.2⟩) (inside:=⟨after,inside.2⟩)
      cases cell with
      | forward => cases prior with | forward _ _ rest => exact step rest
      | reverse i j w neg =>
        cases prior with | reverse _ _ u z begin stop cells rest =>
        obtain ⟨f,present,pt⟩ := Finset.mem_image.mp (step rest)
        exact Finset.mem_image.mpr ⟨f,(Opposite.crossing_iff _ f).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ ((rest.crossing_iff f).mp present)))),pt⟩

end Historical
end DCH.Merger
