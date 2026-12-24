module

public import DCH.Merger.MarkerScheduleSpacing
public import DCH.Merger.ApplyShortcuts
import Mathlib.Tactic

/-! Removing an ineffective shortcut changes neither endpoint of any gap. The recast only transports geometric proofs. No data moves in the schedule. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

variable {K : Finset Shortcut}
local notation "Old" => clippedRegion (upperClosure T) H
local notation "Next" => clippedRegion (upperClosure T) K

namespace MarkerSchedule

def samePoint (eq : Next=Old) (p : PointCertificate S T H) : PointCertificate S T K :=
  p.withExits (eq.symm ▸ p.inside) (eq.symm ▸ p.leftExit) (eq.symm ▸ p.rightExit)

def sameBoundary (eq : Next=Old) (g : BoundaryGap S Old) : BoundaryGap S Next :=
  ⟨g.selectedMarker,g.equality,g.c,g.d,g.innerEdge,g.equalityOnEdge,
    eq.symm ▸ g.equalityOnOuter,eq.symm ▸ g.selectedOnOuter,g.selectedClear⟩

def sameGap (eq : Next=Old) {p q : Point} (w : SlabWitness S T H p q) :
    SlabWitness S T K p q := by
  cases w with
  | point c => exact .point (samePoint eq c)
  | tangent c d g =>
    exact .tangent (samePoint eq c) (samePoint eq d)
      ⟨g.c,g.d,g.edge,g.leftClear,g.rightClear,g.leftTime,g.rightTime,
        g.leftBounds,g.rightBounds,g.leftHit,g.rightHit⟩
  | boundaryRight g => exact .boundaryRight (sameBoundary eq g)
  | boundaryLeft g => exact .boundaryLeft (sameBoundary eq g)
  | trivial c d e p q hp hq f g => exact .trivial c d e p q hp hq (eq.symm ▸ f) (eq.symm ▸ g)
  | pastRight p q f g i j => exact .pastRight p q (eq.symm ▸ f) (eq.symm ▸ g) i j
  | pastLeft p q f g i j => exact .pastLeft p q (eq.symm ▸ f) (eq.symm ▸ g) i j

def recast (eq : Next=Old) (m : MarkerGap S T H) : MarkerGap S T K :=
  ⟨m.lo,m.hi,sameGap eq m.witness⟩

theorem retain (plan : MarkerSchedule Z a b E gs) (eq : Next=Old) :
    MarkerSchedule Z a b E (gs.map (recast eq)) := by
  refine ⟨plan.order,plan.bounded,?_,?_,List.pairwise_map.mpr plan.sorted,?_,?_⟩
  · intro m mm
    obtain ⟨n,mn,rfl⟩ := List.mem_map.mp mm
    exact plan.width _ mn
  · intro m mm
    obtain ⟨n,mn,rfl⟩ := List.mem_map.mp mm
    exact plan.ends _ mn
  · intro m mm
    obtain ⟨n,mn,rfl⟩ := List.mem_map.mp mm
    exact plan.clear _ mn
  · intro x hx hz
    rcases plan.covers x hx hz with h|⟨m,mm,hm⟩
    · exact .inl h
    · exact .inr ⟨_,List.mem_map_of_mem (f:=recast eq) mm,hm⟩

theorem same_columns (eq : Next=Old) :
    (gs.map (recast eq)).map (fun m => (m.lo,m.hi))=gs.map (fun m => (m.lo,m.hi)) :=
  List.map_map

end MarkerSchedule

end DCH.Merger
