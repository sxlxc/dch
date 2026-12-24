module

public import DCH.Merger.ExposedPatch
public import DCH.Merger.SpliceEqualities
import Mathlib.Tactic

/-! Identify the saved equality on either source edge incident to the
removed vertex. Both the direction of the incidence lookup and the
identity of the returned old site follow from the represented archive. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "E" => EdgeEquality S V G
local notation "C" => PointCertificate S V G
local notation "End" => SiteEnd S V G
local notation "Prior" => discretize V G

private theorem flipped (d : Bool) (x : ℝ) : key (!d) x = -key d x := by cases d <;> simp [key]

theorem equality_first {d : Bool} {Q : Finset C} {X : Finset E} {e f : E} {x : ℝ}
    (near : Nearest (!d) Q X (.equality e) x) (mem : f∈X) (after : key d x≤key d f.point.1) :
    key d e.point.1≤key d f.point.1 := by
  have marked : SiteEnd.equality f∈ends Q X := by simp [ends,mem]
  have pos : key (!d) (face (!d) (.equality f)).1≤key (!d) x := by
    rw [equality_face,flipped,flipped]
    exact neg_le_neg after
  have found := near.2.2 _ marked pos
  rw [equality_face,equality_face,flipped,flipped] at found
  exact neg_le_neg_iff.mp found

theorem equality_unique {d : Bool} {Q : Finset C} {X : Finset E} {e f : E} {x : ℝ}
    (left : Nearest d Q X (.equality e) x) (right : Nearest d Q X (.equality f) x) : e=f := by
  have h := (right.2.2 _ left.1 left.2.1).antisymm (left.2.2 _ right.1 right.2.1)
  rw [equality_face,equality_face] at h
  exact SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=SiteEnd.equality e) (a₂:=SiteEnd.equality f) (key_inj d h))

/-- Either orientation of line 16. A strictly inner neighbor has a
unique inward guard on its edge to the exposed point. The equality
is the first archived meeting in the search direction. -/
theorem Sites.inward_edge {a b : End} (archive : Sites table a b) (d : Bool) {z center : Point}
    (edge : if d then Adjacent (upperVertices V) center z else Adjacent (upperVertices V) z center)
    (dom : z.1∈Icc a.point.1 b.point.1) (inner : InnerSpan (UpperChain Prior) center.1)
    (above : roof (UpperChain S) center.1<roof (UpperChain Prior) center.1)
    (below : roof (UpperChain Prior) z.1<roof (UpperChain S) z.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) :
    ∃ e : E, .equality e∈a::archive.records ∧ e∈archive.equalities ∧
      key d e.point.1∈Ioo (key d z.1) (key d center.1) ∧
      Nearest (!d) archive.certs archive.equalities (.equality e) z.1 ∧
      (if d then e.point.2=edgeHeight center z e.point.1 else e.point.2=edgeHeight z center e.point.1) ∧
      (∀ f∈archive.equalities, key d z.1≤key d f.point.1 → key d e.point.1≤key d f.point.1) ∧
      (∀ f : E, Nearest (!d) archive.certs archive.equalities (.equality f) z.1 → f=e) := by
  obtain ⟨le,ri,ml,mr,lt,gt,negative,left_,right_⟩ := archive.inside_contacts dom below
  have ord : key d z.1<key d center.1 := by cases d <;> first | exact edge.2.2.1 | exact neg_lt_neg edge.2.2.1
  have eligible : ∃ p∈a::archive.records, key d (face d p).1≤key d z.1 := by
    cases d
    · exact ⟨_,ml,lt.le⟩
    · exact ⟨_,mr,neg_le_neg gt.le⟩
  obtain ⟨p,chosen⟩ := archive.choose d z.1 center.1 ord dom inner above eligible
  cases chosen with
  | outside near sign => exact (below.not_ge sign).elim
  | inside e inc arc near =>
    have mem : e∈archive.equalities := by simpa [ends] using inc
    refine ⟨e,(archive.index _).mp inc,mem,arc,near,?_,fun f h after => equality_first near h after,fun _ h => equality_unique h near⟩
    have front := (front_unchanged cuts e.inner).mp e.facing
    cases d
    · exact SpliceView.on_incident edge ⟨arc.1.le,arc.2.le⟩ (inner_between edge.1.1 edge.2.1.1 arc) front
    · have rng : e.point.1∈Ioo center.1 z.1 := ⟨neg_lt_neg_iff.mp arc.2,neg_lt_neg_iff.mp arc.1⟩
      exact SpliceView.on_incident edge (Ioo_subset_Icc_self rng) (inner_between edge.1.1 edge.2.1.1 rng) front

end DCH.Merger.Historical
