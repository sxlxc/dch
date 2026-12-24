module

public import DCH.Merger.SearchSpineTables
import Mathlib.Tactic

/-! Resolve only the contact selected by the earliest-port
test. Saved registers bypass the attachment load entirely. -/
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


def contact (g : Store) (pins : Point → Ref) (ps : List Point)
    (lo hi : Option Ref) : TimeM ℕ Ref := do
  TimeM.tick 12
  match lo,hi with
  | some k,_ => return k
  | _,some k => return k
  | _,_ =>
    let z ← SourceFace.earliest ps
    match z with
    | none => return none
    | some p => settle g p.1 (pins p)

theorem contact_eq :
    (contact g pins ps left right).ret=(anchor (normalized g pins) ps left right).ret ∧
    (contact g pins ps left right).time≤(anchor (normalized g pins) ps left right).time+6 := by
  cases left <;> cases right <;>
    simp only [contact,anchor,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure]
  all_goals try exact ⟨trivial,by omega⟩
  cases (SourceFace.earliest ps).ret <;>
    simp [normalized,settle_time,Nat.add_assoc]

def fromPins (g : Store) (pins : Point → Ref) (contacts : SourceFace.Slots)
    (a₀ a₁ a₂ : Physical.Cell) (lo hi : Option Ref) : TimeM ℕ (Option Ref × Option Ref) := do
  TimeM.tick 112
  let start ← contact g pins (readThree contacts a₀ a₁ a₂) lo hi
  let x ← outward g false a₀.point.1 lo start
  let y ← outward g true a₂.point.1 hi start
  return (x,y)

theorem fromPins_eq :
    let actual := fromPins g pins contacts a₀ a₁ a₂ left right
    let old := readGuards g (normalized g pins) contacts a₀ a₁ a₂ left right
    actual.ret=old.ret ∧ actual.time≤789 := by
  obtain ⟨same,bill⟩ := contact_eq (g:=g) (pins:=pins) (ps:=readThree contacts a₀ a₁ a₂)
    (left:=left) (right:=right)
  have fee := readGuards_cost (g:=g) (pins:=normalized g pins) (contacts:=contacts)
    (a₀:=a₀) (a₁:=a₁) (a₂:=a₂) (left:=left) (right:=right)
  simp only [fromPins,readGuards,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,same] at fee ⊢
  exact ⟨trivial,by omega⟩

end Spine
end DCH.Merger.ReversePatch
