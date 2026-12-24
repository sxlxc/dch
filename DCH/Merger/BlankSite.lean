module

public import DCH.Merger.BlankMarks
public import DCH.Merger.CreateRetainVolume
import Mathlib.Tactic

/-! Transporting old forward rows across a blank edit changes only their correctness proofs. -/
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

def equality (e : EdgeEquality S V H) : EdgeEquality S T H :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,by rw [edit.clipped];exact e.facing⟩

def original (e : EdgeEquality S T H) : EdgeEquality S V H :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,by rw [←edit.clipped];exact e.facing⟩

def selected (c : PointCertificate S V H) : PointCertificate S T H :=
  ⟨c.origin,c.rays,by rw [edit.clipped];exact c.inside,
    c.leftTime,c.rightTime,c.leftPos,c.rightPos,
    by rw [edit.clipped];exact c.leftExit,by rw [edit.clipped];exact c.rightExit⟩

def site : Prior → Next
  | .selected c => .selected (edit.selected c)
  | .equality e => .equality (edit.equality e)

theorem point (p : Prior) : (edit.site p).point=p.point := by cases p <;> rfl
theorem markers (p : Prior) : (edit.site p).marks=p.marks := by cases p <;> rfl
theorem red (p : Prior) : (edit.site p).redExit=p.redExit := by cases p <;> rfl
theorem blue (p : Prior) : (edit.site p).blueExit=p.blueExit := by cases p <;> rfl
theorem key (p : Prior) : ownerKey (edit.site p)=ownerKey p := by cases p <;> rfl
theorem toLeft (p : Prior) : (edit.site p).toLeft=p.toLeft := by cases p <;> rfl
theorem toRight (p : Prior) : (edit.site p).toRight=p.toRight := by cases p <;> rfl
theorem selection (p : Prior) : selectionsAt (edit.site p)=selectionsAt p := by cases p <;> rfl

theorem ordered (h : p.Ordered q) : (edit.site p).Ordered (edit.site q) := by
  cases p <;> cases q <;> exact h

def saved (a : Archived tab p q) : Archived tab (edit.site p) (edit.site q) :=
  ⟨a.saved,⟨by simpa only [edit.point] using a.valid.1,edit.ordered a.valid.2.1,
    by simpa only [edit.red,edit.blue] using a.valid.2.2.1,a.valid.2.2.2⟩,
    by simpa only [edit.point] using a.frame⟩

theorem saved_energy (a : Archived tab p q) : (edit.saved a).cell.energy=a.cell.energy := by
  cases p <;> cases q <;> rfl

end SourceFace.Blank

end DCH.Merger
