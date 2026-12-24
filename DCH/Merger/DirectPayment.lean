module

public import DCH.Merger.DirectWindows
public import DCH.Merger.PayloadPayment
import Mathlib.Tactic

/-! Stable phase and stored-state accounting without an incoming rank
potential on the unchanged inner chain. Every inner cursor is read from
the splitter's own remembered absolute indices. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T U V : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "W" => sharpWindows S U
local notation "Ev" => PhaseEvent S T H

theorem PayloadRun.direct_payment {p q : End} {s bands work} (run : PayloadRun W p q s bands work)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (tab : CandidateTable S) (rows : SliceRows p.point q.point s.rows) (frame : CandidateFrame tab p.point q.point s.rows)
    (inner : AlignedArray (UpperChain S) p.point.1 q.point.1) (outer : AlignedArray (UpperChain U) p.point.1 q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (old : Finset Point) (csp : ℕ) (large : 94≤csp)
    (shrunk : upperClosure T ⊆ upperClosure V)
    (past : ∀ z ∈ upperVertices S, z.1 ∈ Ioo p.point.1 q.point.1 → z ∈ interior (upperClosure V) ∧ z ∉ old) :
    ∃ (events : List Ev) (log : RecordedEvents W p q s events) (ov : List (EventViews (UpperChain U))) (ow oc : ℕ),
      let direct := log.direct tab rows frame inner
      EventList W p q events ∧ ArraySubdivision (upperChain_increasing U) outer events ov ow oc ∧
      inspectAll events (direct.emit []) ov = events.map (fun e => ⟨e.answers.1,e.answers.2,e.work W⟩) ∧
      ∀ new : Finset Point, PhaseEvent.selections events ⊆ new →
      (∀ z ∈ S, z ∈ old → z ∈ interior (upperClosure T) → z ∈ new) →
      ((inspectAll events (direct.emit []) ov).map EventAnswer.comparisons).sum + work + (bands.map StoredBand.credit).sum +
        direct.work+ow+oc+(∑ z ∈ S, (phase S T new z).credit csp) ≤
        s.credit+outer.credit+2*closedColumns (UpperChain U) p.toRight.1 q.toLeft.1+2+
        ∑ z ∈ S, (phase S V old z).credit csp := by
  obtain ⟨ev,log,cert,plan,search⟩ := run.recordedAccount model
  obtain ⟨ov,ow,oc,op⟩ := plan.locate (upperChain_increasing U) outer
  let direct := log.direct tab rows frame inner
  have ans := inspectAll_correct direct.fits op.each cert.realized
  refine ⟨ev,log,ov,ow,oc,cert,op,ans,?_⟩
  intro new keep survive
  have scans := cert.work_budget sharpWindows_tight (calls:=0) (by omega)
  have iw := direct.cost
  have cost := op.cost
  have count := PhaseEvent.cardinal cert.pivots
  have area := PhaseEvent.outside_count ev
  have reserve := event_reserve_credit cert model cuts old csp shrunk past new keep survive
  have dec := Nat.mul_le_mul_left (PhaseEvent.reserved ev).card large
  change ((inspectAll ev (direct.emit []) ov).map EventAnswer.comparisons).sum+_+_+direct.work+_+_+_ ≤ _
  rw [ans,List.map_map]
  change (ev.map (PhaseEvent.work W)).sum+_+_+_+_+_+_ ≤ _
  omega

end DCH.Merger
