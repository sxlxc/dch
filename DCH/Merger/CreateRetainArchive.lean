module

public import DCH.Merger.CreateRetainCells
import Mathlib.Tactic

/-! Transfer the opposite held cells without reading or rebuilding them. The new bands refer to exactly the same blocks, ends and energy. -/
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

variable {K : Finset Shortcut} {t : CandidateTable T}
variable (s : Sites tab p q) (h : s.markerSet⊆E)

theorem opposite (old : Opposite (K:=K) t s.bands) :
    ∃rv : Opposite (K:=K) t (keep.sites s h).bands,
      rv.blocks=old.blocks ∧ rv.ends=old.ends ∧ rv.energy=old.energy := by
  induction s with
  | done p =>
    cases old
    exact ⟨.done,rfl,rfl,rfl⟩
  | @step p q r c tail ih =>
    cases c with
    | forward p q ar sound width =>
      cases old with
      | forward _ _ next =>
        obtain ⟨rv,blocks,ends,paid⟩ := ih (more h) next
        exact ⟨.forward _ _ rv,blocks,ends,paid⟩
    | reverse e f width neg =>
      cases old with
      | reverse _ _ x y lo hi cells next =>
        obtain ⟨rv,blocks,ends,paid⟩ := ih (more h) next
        refine ⟨.reverse (keep.equality e) (keep.equality f) x y lo hi cells rv,
          congrArg (List.cons _) blocks,?_,congrArg (cells.energy+·) paid⟩
        simp only [Opposite.ends,ends]

theorem size : (keep.sites s h).records.length=s.records.length := by
  simpa only [List.length_map] using congrArg List.length (keep.records s h)

theorem fields_eq :
    fields (keep.sites s h).certs (keep.sites s h).equalities=fields s.certs s.equalities := by
  rw [←Sites.marker_fields,←Sites.marker_fields,keep.all_marks]

theorem forward_spacing (spacing : SpliceView.SpacedOn T N (fields s.certs s.equalities) (forwardZone S T N)) :
    SpliceView.SpacedOn T N (fields (keep.sites s h).certs (keep.sites s h).equalities) (forwardZone S T N) :=
  (keep.fields_eq s h).symm ▸ spacing

def original (e : EdgeEquality S T N) : EdgeEquality S T H :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,
    (front_unchanged keep.prior e.inner).mpr ((front_unchanged keep.cuts e.inner).mp e.facing)⟩

end Historical.Preserves

end DCH.Merger
