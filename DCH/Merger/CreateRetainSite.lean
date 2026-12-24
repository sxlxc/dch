module

public import DCH.Merger.CreateForwardGlobal
import Mathlib.Tactic

/-! Renewing shortcuts preserves inside tests and every marked ray exit. Reuse the ray parameters, equality rows and stored ordinary splitters. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical.Preserves
variable {N : Finset Shortcut} (keep : Preserves S T H N E)
local notation "Next" => SiteEnd S T N
local notation "U" => discretize T H
local notation "D" => discretize T N

include keep in
theorem cuts : ∀k∈N,k.Local (upperClosure S) (upperClosure T) :=
  fun k mk => (keep.active k mk).2

def equality (e : EdgeEquality S T H) : EdgeEquality S T N :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,
    (front_unchanged keep.cuts e.inner).mpr ((front_unchanged keep.prior e.inner).mp e.facing)⟩

def selected (c : PointCertificate S T H) (m : (SiteEnd.selected c).marks⊆E) : PointCertificate S T N :=
  c.withExits ((clipped_classification keep.cuts c.rays.vertex.1).2.mpr
    ((clipped_classification keep.prior c.rays.vertex.1).2.mp c.inside))
    (keep.contacts _ (m (SiteEnd.selected c).exit_mem.1) c.leftExit)
    (keep.contacts _ (m (SiteEnd.selected c).exit_mem.2) c.rightExit)

def site (p : Endpoint) (m : p.marks⊆E) : Next := by
  cases p with
  | selected c => exact .selected (keep.selected c m)
  | equality e => exact .equality (keep.equality e)

variable (mp : p.marks⊆E) (mq : q.marks⊆E)

theorem point : (keep.site p mp).point=p.point := by cases p <;> rfl
theorem markers : (keep.site p mp).marks=p.marks := by cases p <;> rfl
theorem red : (keep.site p mp).redExit=p.redExit := by cases p <;> rfl
theorem blue : (keep.site p mp).blueExit=p.blueExit := by cases p <;> rfl
theorem key : ownerKey (keep.site p mp)=ownerKey p := by cases p <;> rfl
theorem left : (keep.site p mp).toLeft=p.toLeft := by cases p <;> rfl
theorem right : (keep.site p mp).toRight=p.toRight := by cases p <;> rfl
theorem selection : selectionsAt (keep.site p mp)=selectionsAt p := by cases p <;> rfl

theorem order (h : p.Ordered q) : (keep.site p mp).Ordered (keep.site q mq) := by
  cases p <;> cases q <;> exact h

def saved (a : Archived tab p q) : Archived tab (keep.site p mp) (keep.site q mq) :=
  ⟨a.saved,⟨by simpa only [keep.point] using a.valid.1,keep.order mp mq a.valid.2.1,
    by simpa only [keep.red,keep.blue] using a.valid.2.2.1,a.valid.2.2.2⟩,
    by simpa only [keep.point] using a.frame⟩

theorem saved_energy (a : Archived tab p q) : (keep.saved mp mq a).cell.energy=a.cell.energy := by
  cases p <;> cases q <;> rfl

theorem inner (p : Endpoint) : p.point∈upperClosure S := by
  cases p with
  | selected c => exact c.rays.vertex.1
  | equality e => exact e.inner

include keep in
theorem zone {x : ℝ} (span_ : Spans (UpperChain S) x) (outer : Spans (UpperChain U) x) :
    x∈forwardZone S T N ↔ x∈forwardZone S T H := by
  have newSpan : Spans (UpperChain D) x := (discretize_span x).mpr ((discretize_span x).mp outer)
  let z := (x,roof (UpperChain S) x)
  have inside : z∈upperClosure S := closure_iff_roof.mpr ⟨span_,le_rfl⟩
  have same : z∈upperClosure D ↔ z∈upperClosure U := by
    rw [discretize_exact,discretize_exact,(clipped_classification keep.cuts inside).1,
      (clipped_classification keep.prior inside).1]
  rw [closure_iff_roof,closure_iff_roof] at same
  exact ⟨fun h => (same.mp ⟨newSpan,h⟩).2,fun h => (same.mpr ⟨outer,h⟩).2⟩

end Historical.Preserves

end DCH.Merger
