module

public import DCH.Merger.CreateRetainVolume
public import DCH.Merger.ReestablishReverseHeld
import Mathlib.Tactic

/-! The parked three-block splitter, including its geometric coloring and supporting tangent, needs no new searches when only the outer shortcuts change. -/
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

open OracleArray TreeSplitter ArchiveSpace

def joinedGap {x y : PointCertificate S T H} {read : ℝ→SiteInput S}
    (mx : (SiteEnd.selected x).marks⊆E) (my : (SiteEnd.selected y).marks⊆E)
    (state : GapState read x y) :
    GapState read (keep.selected x mx) (keep.selected y my) :=
  ⟨state.keys,state.splitter,state.rows,state.colors,state.covered,by
    obtain ⟨t⟩ := state.tangent
    exact ⟨t.c,t.d,t.edge,t.leftClear,t.rightClear,t.leftTime,t.rightTime,
      t.leftBounds,t.rightBounds,t.leftHit,t.rightHit⟩⟩

variable (mp : p.marks⊆E) (mq : q.marks⊆E)

def heldCell (c : HeldCell tab p q) : HeldCell tab (keep.site p mp) (keep.site q mq) := by
  cases c with
  | payload ar => exact .payload (keep.saved mp mq ar)
  | joined x y read state sep full rows frame keys =>
    exact .joined _ _ read (keep.joinedGap mp mq state) sep full rows frame keys

theorem held_copy (c : HeldCell tab p q) :
    ReverseWing.token (keep.heldCell mp mq c)=ReverseWing.token c ∧
    (keep.heldCell mp mq c).energy=c.energy ∧ heldRows (keep.heldCell mp mq c)=heldRows c := by
  cases c with
  | payload ar => cases p <;> cases q <;> exact ⟨rfl,rfl,rfl⟩
  | joined => exact ⟨rfl,rfl,rfl⟩

end Historical.Preserves

end DCH.Merger
