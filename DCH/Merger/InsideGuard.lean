module

public import DCH.Merger.HistoricalSlice
import Mathlib.Tactic

/-! The inside branch chooses the existing equality at the edge of the
reversed streak through the true neighbor. Both orientations are read
from the old archived polarity, including ray/edge column coincidences. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "C" => PointCertificate S V G
local notation "Prior" => discretize V G

theorem reversal_no_marker {e f : E} (negative : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain Prior) x<roof (UpperChain S) x)
    (Q : Finset C) (X : Finset E) (v : Point) (mark : v∈fields Q X) : v.1∉Ioo e.point.1 f.point.1 := by
  have clean (u : End) : roof (UpperChain S) u.point.1 ≤ roof (UpperChain Prior) u.point.1 :=
    (site_height u).symm.le.trans (closure_iff_roof.mp (endpoint_mem u)).2
  intro range
  rcases mem_fields false mark with ⟨c,_,atEnd⟩|⟨j,_,rfl⟩
  · rcases le_or_gt c.origin.1 e.point.1 with left|past
    · have bound := before_contact (.selected c) e left
      rcases atEnd with rfl|rfl
      · exact range.1.not_ge bound
      · exact range.1.not_ge (c.origin_mem.1.trans left)
    · have right : f.point.1≤c.origin.1 := le_of_not_gt (fun before =>
        (negative _ ⟨past,before⟩).not_ge (clean (.selected c)))
      have bound := after_contact f (.selected c) right
      rcases atEnd with rfl|rfl
      · exact range.2.not_ge (right.trans c.origin_mem.2)
      · exact range.2.not_ge bound
  · exact (negative _ range).not_ge (clean (.equality j))

theorem face_field (d : Bool) {Q : Finset C} {X : Finset E} {p : End} (mem : p∈ends Q X) : face d p∈fields Q X := by
  cases p with
  | equality e =>
    have h : e∈X := by simpa [ends] using mem
    rw [equality_face]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  | selected c =>
    have h := selected_mem mem
    cases d with
    | false => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
    | true => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))

theorem Sites.inside_contacts {a b : End} (archive : Sites table a b) {x : ℝ} (range : x∈Icc a.point.1 b.point.1)
    (neg : roof (UpperChain Prior) x<roof (UpperChain S) x) :
    ∃ e f : E, .equality e∈a::archive.records ∧ .equality f∈a::archive.records ∧ e.point.1<x ∧ x<f.point.1 ∧
      (∀ z∈Ioo e.point.1 f.point.1, roof (UpperChain Prior) z<roof (UpperChain S) z) ∧
      Nearest false archive.certs archive.equalities (.equality e) x ∧
      Nearest true archive.certs archive.equalities (.equality f) x := by
  obtain ⟨e,f,em,fm,_,⟨lo,hi⟩,_,sign⟩ := archive.negative range neg
  refine ⟨e,f,em,fm,lo,hi,sign,⟨(archive.index _).mpr em,lo.le,?_⟩,⟨(archive.index _).mpr fm,neg_le_neg hi.le,?_⟩⟩
  · intro q mem less
    change q.toRight.1≤e.point.1
    exact le_of_not_gt (fun h => reversal_no_marker sign _ _ _ (face_field false mem) ⟨h,lt_of_le_of_lt less hi⟩)
  · intro p mem less
    change -p.toLeft.1 ≤ -f.point.1
    apply neg_le_neg
    exact le_of_not_gt (fun h => reversal_no_marker sign _ _ _ (face_field true mem) ⟨lo.trans_le (neg_le_neg_iff.mp less),h⟩)

end DCH.Merger.Historical
