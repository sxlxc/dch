module

public import DCH.Merger.Machine.ReplaceDirectBordered

import Mathlib.Tactic

/-! The two input walks and the initial list of locators are part of the creation bill. Public clients do not receive the boundary locators. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Bordered
open Seeding Rim
open PaperReplace.Extended (Domain within_pad lift_bound)
open PaperReplace.Extended.Adapter
variable {f : Rim.Frame} {R : Finset Point} {Y : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length

def buildFee := createRate 125*9+createPeak*9+1600
def rate := buildFee+callRate 125+callPeak 125*9+1152

theorem bounds : buildFee≤rate ∧ callRate 125≤rate ∧ callPeak 125*9≤rate ∧ 1152≤rate := by
  unfold rate
  omega

private theorem combined {k j a b t φ p n g h m : ℕ}
    (time : t+φ≤k*(1+a+b)) (peak : p≤j*(1+a+b))
    (held : n≤1152*(1+a+b)) (input : g=20*(a+b)+108)
    (output : h=12*m+18) (length : m≤a+b) :
    t+(g+h)+φ≤(k+j+1600)*(1+a+b) ∧ p+n+(g+h)≤(k+j+1600)*(1+a+b) := by
  rw [Nat.add_mul,Nat.add_mul]
  constructor <;> omega

theorem create_total (h : f.Suitable R) (ok : Domain R I) :
    ∃r,(ops f).create I.left I.right r := by
  obtain ⟨raw,run⟩ := Direct.create false (h.legal ok.within ok.legal)
    (ok.geometry h).1 (ok.geometry h).2 (h.cover ok.within ok.gp ok.ex false).1
  exact ⟨publish f I raw,(entry f I).1,raw,run,rfl⟩

theorem create_correct (h : f.Suitable R) (ok : Domain R I) {r : CallResult (State f)}
    (run : (ops f).create I.left I.right r) :
    ∃loc, rep r.state I loc ∧ r.output=I.visible.map loc.locate ∧
      r.time+potential r.state≤rate*(1+I.left.length+I.right.length) ∧
      r.peak≤rate*(1+I.left.length+I.right.length) := by
  obtain ⟨_,raw,started,rfl⟩ := run
  have init : Direct.Created (A) raw := started.correct
  have output := init.output
  rw [h.visible ok.within] at output
  have erased := trim_exact f I.visible raw.state.loc
  rw [←output] at erased
  have bill := (init.cost 125).trans (lift_bound f I _)
  have peak := init.peak.trans (lift_bound f I _)
  have held := init.live.trans (lift_bound f I 128)
  obtain ⟨time,space⟩ := combined bill peak held (entry f I).2 erased.2 (Creation.visible_length I)
  have factor := Nat.mul_le_mul_right (1+I.left.length+I.right.length) bounds.1
  exact ⟨raw.state.locators,⟨rfl,init.valid,rfl⟩,erased.1,time.trans factor,space.trans factor⟩

end Direct.Bordered

end DCH.Merger.Physical.PaperReplace
