module

public import DCH.Merger.BlankSite
import Mathlib.Tactic

/-! The stored forward certificate and every suspended search survive the F branch with identical order, keys, energy and number of rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace.Blank
variable {l r : Point} {v : SpliceView} {x : ℝ} {V : Finset Point} {old : List CutGuard}
  {p q z : SiteEnd S V H} {tab : CandidateTable S}
variable (edit : Blank v V T H old l r)
local notation "Prior" => SiteEnd S V H
local notation "Next" => SiteEnd S T H

def cell (c : Cell tab p q) : Cell tab (edit.site p) (edit.site q) := by
  cases c with
  | forward p q ar sound width =>
    let f := edit.saved ar
    have gap := SiteEnd.covered_gap _ _ f.valid.2.1 (f.valid.1.search_covered f.valid.2.2.1 f.valid.2.2.2)
    refine .forward _ _ f ⟨gap,?_⟩ (by simpa only [edit.point] using width)
    intro x pos
    simp only [edit.point] at pos
    rw [edit.discretized]
    exact sound.2 _ pos
  | reverse e f width sign =>
    refine .reverse (edit.equality e) (edit.equality f) width ?_
    rw [edit.discretized]
    exact sign

theorem cell_energy (c : Cell tab p q) : (edit.cell c).energy=c.energy := by
  cases c with
  | forward p q a => exact edit.saved_energy a
  | reverse => rfl

theorem cell_keys (c : Cell tab p q) : (edit.cell c).crossingKeys=c.crossingKeys := by
  cases c <;> rfl

theorem cell_rows (c : Cell tab p q) : ArchiveSpace.rows (edit.cell c)=ArchiveSpace.rows c := by
  cases c with
  | forward p q => cases p <;> cases q <;> rfl
  | reverse => rfl

def sites : {p q : Prior} → Sites tab p q → Sites tab (edit.site p) (edit.site q)
  | _,_,.done _ => .done _
  | _,_,.step c tail => .step (edit.cell c) (sites tail)

variable (s : Sites tab p q)

theorem energy : (edit.sites s).energy=s.energy := by
  induction s with
  | done => rfl
  | step c tail ih => exact congrArg₂ Nat.add (edit.cell_energy _) ih

theorem rows : ArchiveSpace.forwardRows (edit.sites s)=ArchiveSpace.forwardRows s := by
  induction s with
  | done => rfl
  | step c tail ih => exact congrArg₂ Nat.add (edit.cell_rows _) ih

theorem keys : (edit.sites s).rowKeys=s.rowKeys := by
  induction s with
  | done => rfl
  | step c tail ih => simp only [sites,Sites.rowKeys,edit.key,edit.cell_keys,ih]

theorem records : (edit.sites s).records=s.records.map edit.site := by
  induction s with
  | done => rfl
  | step c tail ih => simp only [sites,Sites.records,List.map_cons,ih]

theorem origins : (edit.sites s).selected=s.selected := by
  induction s with
  | done => exact edit.selection _
  | step c tail ih => exact congrArg₂ (·∪·) (edit.selection _) ih

theorem all_marks : (edit.sites s).markerSet=s.markerSet := by
  have one {U : Finset Point} {p q z : SiteEnd S U H} (c : Cell tab p q) (tail : Sites tab q z) :
      (Sites.step c tail).markerSet=p.marks∪tail.markerSet := by
    simp [Sites.markerSet,endMarks,Sites.records,Finset.biUnion_insert]
  induction s with
  | done => simp [sites,Sites.markerSet,endMarks,Sites.records,edit.markers]
  | step c tail ih => simp only [sites,one,edit.markers,ih]

theorem fields_eq : fields (edit.sites s).certs (edit.sites s).equalities=fields s.certs s.equalities := by
  rw [←Sites.marker_fields,←Sites.marker_fields,edit.all_marks]

theorem forward_spacing (spacing : SpliceView.SpacedOn V H (fields s.certs s.equalities) (forwardZone S V H)) :
    SpliceView.SpacedOn T H (fields (edit.sites s).certs (edit.sites s).equalities) (forwardZone S T H) := by
  unfold SpliceView.SpacedOn forwardZone
  rw [edit.chain,edit.fields_eq,edit.discretized]
  exact spacing

end SourceFace.Blank

end DCH.Merger
