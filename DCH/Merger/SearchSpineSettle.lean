module

public import DCH.Merger.SearchSpineLanding
public import DCH.Merger.SearchSpinePinNames
import Mathlib.Tactic

/-! A valid contact attachment needs to name just one bounding
station. Resolving the attachment uses exactly one incoming link. This
contract is invariant under a change of the other endpoint. -/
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

variable {at_ : ℝ} {ptr : Ref} {pins : Point → Ref}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex

def Placed (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    (pins : Point → Ref) :=
  ∀z∈ClippedChain T H, z.1∈Icc u.point.1 w.point.1 → z.1∈forwardZone S T H →
    Home w.point (ss.slots++held rev) z.1 (pins z)

theorem OnCell.settles (line : Line a c xs) (valid : Valid g xs)
    (m : x∈xs) (on : OnCell c x at_ ptr) :
    (settle g at_ ptr).ret=atGuard c (preceding x at_) := by
  rcases on with ⟨low,hi,rfl⟩|⟨_,hi,rfl⟩
  · rw [preceding,ite_eq_left hi]
    exact settle_next line valid m low
  · rw [settle_before line valid m,preceding]
    split <;> rfl

def normalized (g : Store) (pins : Point → Ref) (z : Point) :=
  (settle g z.1 (pins z)).ret

theorem Placed.pinned (stored : Placed ss rev pins) (live : Resident g ss rev) :
    Pinned ss (normalized g pins) := by
  obtain ⟨xs,cv,valid⟩ := live
  intro z m pos yes
  obtain ⟨x,member,on⟩ := stored _ m pos yes
  have range : z.1∈Icc x.1.1 x.2.1.1 :=
    on.elim (fun h => ⟨h.1,h.2.1.le⟩) (fun h => ⟨h.1.le,h.2.1⟩)
  obtain ⟨j,land,eq⟩ := slot_lands ss rev member range yes
  exact ⟨j,land,(on.settles cv.1 valid (cv.2.mem_iff.mpr member)).trans (congrArg _ eq)⟩

theorem Pinned.names {src : List Physical.Cell} {guide : Stations.Guide}
    {nameAt : End → ℕ} (stored : Pinned ss pins) (live : Resident g ss rev)
    (ok : guide.Valid ss src nameAt) : PinNames ss nameAt g guide pins := by
  intro z m pos yes
  obtain ⟨e,land,eq⟩ := stored _ m pos yes
  obtain ⟨f,other,id_⟩ := ok.pinned _ m pos yes
  have same := land.unique other
  subst f
  rw [eq,←ok.names]
  exact alias_of ok.line live land.mem (congrArg PointerMachine.Word.ptr id_)

end Spine
end DCH.Merger.ReversePatch
