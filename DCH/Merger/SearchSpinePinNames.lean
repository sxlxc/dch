module

public import DCH.Merger.SearchSpineReadGuards
import Mathlib.Tactic

/-! Interpret station addresses carried on the clipped input cells.
This is a relation on existing fields. The executable reader takes the
fields as input and makes no table of point-to-address conversions. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine ClipAccess
variable {guide : Stations.Guide} {nameAt : SiteEnd S T H → ℕ}
  {lo hi saved : Word} {left right saved' : Option Ref} {pins : Point → Ref}
  {contacts : SourceFace.Slots} {ps : List Point} {src : List Physical.Cell}
  {a₀ a₁ a₂ : Physical.Cell} {old : List CutGuard}

def PinNames (site : Sites table u w) (nameAt : End → ℕ) (g : Store)
    (guide : Stations.Guide) (pins : Point → Ref) :=
  ∀z∈ClippedChain T H, z.1∈Icc u.point.1 w.point.1 → z.1∈forwardZone S T H →
    Alias site nameAt g (.ptr (guide.pins z)) (pins z)

theorem pin_names (live : Resident g ss rev) (ok : guide.Valid ss src nameAt) :
    ∃pins,PinNames ss nameAt g guide pins := by
  rw [←ok.names]
  have attached (z : Point) :
      ∃r, z∈ClippedChain T H → z.1∈Icc u.point.1 w.point.1 → z.1∈forwardZone S T H →
        Alias ss guide.names.atSite g (.ptr (guide.pins z)) r := by
    by_cases hit : z∈ClippedChain T H ∧ z.1∈Icc u.point.1 w.point.1 ∧ z.1∈forwardZone S T H
    · obtain ⟨e,land,eq⟩ := ok.pinned _ hit.1 hit.2.1 hit.2.2
      exact ⟨_,fun _ _ _ => alias_of ok.line live land.mem (congrArg Word.ptr eq)⟩
    · exact ⟨none,fun m pos yes => (hit ⟨m,pos,yes⟩).elim⟩
  exact Classical.axiomOfChoice attached

theorem PinNames.pinned (attached : PinNames ss nameAt g guide pins) (ok : guide.Valid ss src nameAt) :
    Pinned ss pins := by
  intro z m pos yes
  have stable := attached _ m pos yes
  obtain ⟨e,land,eq⟩ := ok.pinned _ m pos yes
  rw [ok.names] at eq
  exact ⟨e,land,stable.unambiguous _ ⟨e,land.mem,congrArg Word.ptr eq,rfl⟩⟩

theorem PinNames.unique {other : Point → Ref}
    (one : PinNames ss nameAt g guide pins) (two : PinNames ss nameAt g guide other)
    {z : Point} (mem : z∈ClippedChain T H) (pos : z.1∈Icc u.point.1 w.point.1)
    (zone : z.1∈forwardZone S T H) : pins z=other z :=
  (one _ mem pos zone).unambiguous _ (two _ mem pos zone).matches'

end Spine
end DCH.Merger.ReversePatch
