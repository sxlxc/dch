module

public import DCH.Merger.CreateRetainArchive
public import DCH.Merger.ArchiveSpace
import Mathlib.Tactic

/-! The renewed forward certificate uses the same number of rows. Its point credits and both energies are unchanged. -/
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

theorem cell_storage {c : Cell tab p q} (mp : p.marks⊆E) (mq : q.marks⊆E) :
    ArchiveSpace.rows (keep.cell mp mq c)=ArchiveSpace.rows c := by
  cases c with
  | forward p q => cases p <;> cases q <;> rfl
  | reverse => rfl

theorem rows (s : Sites tab p q) (h : s.markerSet⊆E) :
    ArchiveSpace.forwardRows (keep.sites s h)=ArchiveSpace.forwardRows s := by
  induction s with
  | done => rfl
  | step c tail ih =>
    exact congrArg₂ Nat.add (keep.cell_storage (c:=c) _ _) (ih (more h))

variable {K : Finset Shortcut} {t : CandidateTable T}

theorem volume (s : Sites tab p q) (h : s.markerSet⊆E)
    {old : Opposite (K:=K) t s.bands} {rv : Opposite (K:=K) t (keep.sites s h).bands}
    (blocks : rv.blocks=old.blocks) :
    ArchiveSpace.volume (keep.sites s h) rv=ArchiveSpace.volume s old := by
  simp only [ArchiveSpace.volume,keep.size,keep.rows,blocks]

end Historical.Preserves

end DCH.Merger
