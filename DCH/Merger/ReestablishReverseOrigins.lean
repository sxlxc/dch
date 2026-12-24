module

public import DCH.Merger.ReestablishOpeningPieces
import Mathlib.Tactic

/-! A selected origin retained in a physical reverse cell is represented
in the complete archive's selection family. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable T}
local notation "End" => SiteEnd T S K

theorem HeldSites.origin_in_records {a b : End} (s : HeldSites tab a b) {x : Point} (h : x∈s.origins) :
    ∃ c : PointCertificate T S K, .selected c∈s.ends ∧ c.origin=x := by
  induction s with
  | done => simp [origins] at h
  | @step a b z cell tail ih =>
    rw [step_origins] at h
    rcases Finset.mem_union.mp h with first|last
    · rcases Finset.mem_union.mp first with left|right
      · cases a with
        | equality => simp [endOrigins,SiteEnd.names] at left
        | selected c => exact ⟨c,Finset.mem_insert_self ..,by symm; simpa [endOrigins,SiteEnd.names] using left⟩
      · cases b with
        | equality => simp [endOrigins,SiteEnd.names] at right
        | selected c => exact ⟨c,Finset.mem_insert_of_mem tail.first_end,by symm; simpa [endOrigins,SiteEnd.names] using right⟩
    · obtain ⟨c,m,eq⟩ := ih last
      exact ⟨c,Finset.mem_insert_of_mem m,eq⟩

theorem Opposite.retains_cells {a b : End} (s : HeldSites tab a b) {bs : List (SiteBand S T G)} (prior : Opposite (K:=K) tab bs)
    (stored : s.ends⊆prior.ends) : s.origins⊆prior.selections.image PointCertificate.origin := by
  intro z mem
  obtain ⟨c,record,eq⟩ := s.origin_in_records mem
  exact Finset.mem_image.mpr ⟨c,selected_mem (prior.record_index ▸ stored record),eq⟩

theorem HeldSites.recorded_origin {a b : End} (s : HeldSites tab a b) (c : PointCertificate T S K) (mem : .selected c∈s.ends) :
    c.origin∈s.origins ∨ b=.selected c := by
  induction s with
  | done p => exact .inr ((Finset.mem_singleton.mp mem).symm)
  | @step p q r cell tail ih =>
    rcases Finset.mem_insert.mp mem with same|next
    · subst p; exact .inl (by simp [step_origins,endOrigins,SiteEnd.names])
    · exact (ih next).imp_left (fun h => Finset.mem_union_right _ h)

theorem Opposite.selection_iff {bs : List (SiteBand S T G)} (prior : Opposite (K:=K) tab bs) (c : PointCertificate T S K) : c∈prior.selections ↔ SiteEnd.selected c∈prior.ends := by
  rw [prior.record_index]
  exact ⟨sel_end,selected_mem⟩

theorem Opposite.reverse_origins {bs : List (SiteBand S T G)} {e f : EdgeEquality S T G} {u v : EdgeEquality T S K} (lo : u.point=e.point) (hi : v.point=f.point)
    (cells : HeldSites tab (.equality u) (.equality v)) (s : Opposite (K:=K) tab bs) :
    (Opposite.reverse e f u v lo hi cells s).selections.image PointCertificate.origin=cells.origins∪s.selections.image PointCertificate.origin := by
  ext x
  constructor
  · intro mem
    obtain ⟨c,selected,rfl⟩ := Finset.mem_image.mp mem
    have hit := ((Opposite.reverse e f u v lo hi cells s).selection_iff c).mp selected
    simp only [ends,Finset.mem_insert,reduceCtorEq,false_or,Finset.mem_union] at hit
    rcases hit with past|more
    · exact Finset.mem_union_left _ ((cells.recorded_origin c past).resolve_right (by simp))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((s.selection_iff c).mpr more))
  · intro mem
    rcases Finset.mem_union.mp mem with local_|other
    · obtain ⟨c,m,eq⟩ := cells.origin_in_records local_
      exact Finset.mem_image.mpr ⟨c,((Opposite.reverse e f u v lo hi cells s).selection_iff c).mpr (by simp [ends,m]),eq⟩
    · obtain ⟨c,m,eq⟩ := Finset.mem_image.mp other
      have hit := (s.selection_iff c).mp m
      exact Finset.mem_image.mpr ⟨c,((Opposite.reverse e f u v lo hi cells s).selection_iff c).mpr (by simp [ends,hit]),eq⟩

end DCH.Merger
