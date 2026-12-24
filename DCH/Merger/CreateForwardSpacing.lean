module

public import DCH.Merger.CreateForwardExterior
public import DCH.Merger.SpliceExtremeLocality
import Mathlib.Tactic

/-! Reuse the old spacing guarantee on any interval that lies outside the renewal. The old wing can be approached through either of the two inverted margins. -/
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

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

open CreateShortcuts
variable {after_ : Sites tab p q} {n : ℕ} {retained : Finset Shortcut}
local notation "a_" => Prod.fst (SiteEnd.toRight i)
local notation "b_" => Prod.fst (SiteEnd.toLeft j)
local notation "U" => discretize T H

variable {patch : ArchivePatch part after_ n}
local notation "pre_" => Prod.fst (SiteEnd.toRight (Expanded.low (ArchivePatch.old patch)))
local notation "post_" => Prod.fst (SiteEnd.toLeft (Expanded.high (ArchivePatch.old patch)))

theorem FringeInput.old_anchors (h : FringeInput part prior v l r' T) (bracket : patch.Brackets l r')
    {x z : ℝ} (left : ∃m∈after_.markerSet,m.1≤x) (right : ∃m∈after_.markerSet,z≤m.1) :
    (∃m∈all_.markerSet,m.1≤x) ∧ (∃m∈all_.markerSet,z≤m.1) := by
  obtain ⟨u,um,le⟩ := left
  obtain ⟨w,wm,ge⟩ := right
  obtain ⟨front,back⟩ := h.same_wings patch bracket
  have mn : p.toLeft∈patch.old.front.markerSet := front ▸ patch.window.before.first_mark
  have mx : q.toRight∈patch.old.back.markerSet := back ▸ patch.window.after.stop_mark
  exact ⟨⟨_,patch.old.localPart.front_marks mn,(after_.schedule.bounded u um).1.trans le⟩,
    ⟨_,patch.old.localPart.back_marks mx,ge.trans (after_.schedule.bounded w wm).2⟩⟩

theorem FringeInput.old_zone (h : FringeInput part prior v l r' T) {x : ℝ}
    (span_ : Spans (UpperChain U) x) (zone : x∈forwardZone S T H) :
    x∈forwardZone S V H := by
  have at_ : (x,roof (UpperChain S) x)∈upperClosure U := closure_iff_roof.mpr ⟨span_,zone⟩
  rw [discretize_exact] at at_
  have early := clippedRegion_mono h.shrink H at_
  rw [←discretize_exact] at early
  exact (closure_iff_roof.mp early).2

theorem FringeInput.spaced_wings (h : FringeInput part prior v l r' T) (bracket : patch.Brackets l r')
    {u m w z e : Point}
    (hu : u∈ClippedChain T H) (hm : m∈ClippedChain T H) (hw : w∈ClippedChain T H)
    (hz : z∈ClippedChain T H) (he : e∈ClippedChain T H)
    (um : u.1<m.1) (mw : m.1<w.1) (wz : w.1<z.1) (ze : z.1<e.1)
    (zone : Icc u.1 e.1⊆forwardZone S T H)
    (left : ∃f∈after_.markerSet,f.1≤u.1) (right : ∃f∈after_.markerSet,e.1≤f.1)
    (off : ∀x∈Icc u.1 e.1,x∉Ioo a_ b_) :
    ∃f∈after_.markerSet,f.1∈Icc u.1 e.1 := by
  by_contra miss
  have width := ((um.trans mw).trans (wz.trans ze)).le
  have span_ {x} (m : x∈Icc u.1 e.1) := span_between (R:=U) (p:=u) (q:=e)
    (by rw [discretize_exact]; exact hu.1) (by rw [discretize_exact]; exact he.1) m
  have outer {x} (ix : x∈Icc u.1 e.1) := h.exterior bracket (span_ ix) (zone ix)
    (fun ⟨f,m,eq⟩ => miss ⟨f,m,eq.symm ▸ ix⟩) (off x ix)
  have vert {x : Point} (hx : x∈ClippedChain T H) (ix : x.1∈Icc u.1 e.1) :=
    (h.edit.outside_vertex H (outer ix).1).mpr hx
  obtain ⟨low,high⟩ := h.old_anchors bracket left right
  have prev : SpliceView.SpacedOn V H all_.markerSet (forwardZone S V H) :=
    all_.marker_fields.symm ▸ h.spaced
  obtain ⟨f,mf,inside⟩ := prev u (vert hu ⟨le_rfl,width⟩) m (vert hm ⟨um.le,(mw.trans (wz.trans ze)).le⟩)
    w (vert hw ⟨(um.trans mw).le,(wz.trans ze).le⟩) z (vert hz ⟨((um.trans mw).trans wz).le,ze.le⟩)
    e (vert he ⟨width,le_rfl⟩) um mw wz ze (fun _ ix => h.old_zone (span_ ix) (zone ix)) low high
  obtain ⟨front,back⟩ := h.same_wings patch bracket
  apply miss
  refine ⟨f,?_,inside⟩
  rcases (outer inside).2 with lt|gt
  · exact patch.window.front_marks (front.symm ▸ patch.old.localPart.left_of mf lt)
  · exact patch.window.back_marks (back.symm ▸ patch.old.localPart.right_of mf gt)

end Historical

end DCH.Merger
