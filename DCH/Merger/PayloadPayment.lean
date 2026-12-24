module

public import DCH.Merger.PayloadAccounting
public import DCH.Merger.RepairCredit
import Mathlib.Tactic

/-! Charge the actual protected-array search, trimming, geometric scans,
vertical location and retained states to the stable vertex phases. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T U V : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "W" => sharpWindows S U
local notation "Event" => PhaseEvent S T H

theorem PayloadRun.payment {p q : End} {s bands work} (run : PayloadRun W p q s bands work)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (inner : AlignedArray (UpperChain S) p.point.1 q.point.1) (outer : AlignedArray (UpperChain U) p.point.1 q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (old : Finset Point) (csp : ℕ) (large : 117≤csp)
    (shrunk : upperClosure T ⊆ upperClosure V)
    (past : ∀ z ∈ upperVertices S, z.1 ∈ Ioo p.point.1 q.point.1 → z ∈ interior (upperClosure V) ∧ z ∉ old) :
    ∃ (events : List Event) (iv : List (EventViews (UpperChain S))) (ov : List (EventViews (UpperChain U))) (iw ic ow oc : ℕ),
      EventList W p q events ∧ ArraySubdivision (upperChain_increasing S) inner events iv iw ic ∧
      ArraySubdivision (upperChain_increasing U) outer events ov ow oc ∧
      inspectAll events iv ov = events.map (fun e => ⟨e.answers.1,e.answers.2,e.work W⟩) ∧ ∀ new : Finset Point,
      PhaseEvent.selections events ⊆ new → (∀ z ∈ S, z ∈ old → z ∈ interior (upperClosure T) → z ∈ new) →
      ((inspectAll events iv ov).map EventAnswer.comparisons).sum + work + (bands.map StoredBand.credit).sum + iw+ic+ow+oc+
        (∑ z ∈ S, (phase S T new z).credit csp) ≤
        s.credit+inner.credit+outer.credit+2*closedColumns (UpperChain U) p.toRight.1 q.toLeft.1+2+
        ∑ z ∈ S, (phase S V old z).credit csp := by
  obtain ⟨ev,iv,ov,iw,ic,ow,oc,cert,ip,op,ans,budget⟩ := run.located model inner outer
  refine ⟨ev,iv,ov,iw,ic,ow,oc,cert,ip,op,ans,?_⟩
  intro new keep survive
  have count := PhaseEvent.cardinal cert.pivots
  have area := PhaseEvent.outside_count ev
  have reserve := event_reserve_credit cert model cuts old csp shrunk past new keep survive
  have dec := Nat.mul_le_mul_left (PhaseEvent.reserved ev).card large
  omega

end DCH.Merger
