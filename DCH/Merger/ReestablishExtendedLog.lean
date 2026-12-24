module

public import DCH.Merger.ReestablishExtendSlice
public import DCH.Merger.ReestablishStreakLog
import Mathlib.Tactic

/-! Reestablish a single-open reverse site starting directly on a framed
slice. Its output includes the actual payload steps and search log along
with the records to retain for the next call. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter OracleArray
open scoped Classical
variable {S T : Finset Point} {K : Finset Shortcut} {tab : CandidateTable T}
local notation "End" => SiteEnd T S K
local notation "D" => discretize S K
local notation "W" => sharpWindows T D

structure OpenLog (tab : CandidateTable T) (p q : End) (full : Slice (SiteInput T)) where
  ready : HeldSites tab p q
  bands : List (StoredBand T S K)
  work : ℕ
  run : PayloadRun W p q (.fresh full) bands work
  events : List (PhaseEvent T S K)
  records : RecordedEvents W p q (.fresh full) events
  ordered : EventList W p q events
  produced : records.Production bands work
  retained : KeptPayloads tab bands ready
  kept : PhaseEvent.selections events⊆ready.origins

theorem Extended.store_at {p q : End} {arr : ColumnArray (UpperChain T)} {before fresh : ℕ} (out : Extended tab arr p q before fresh)
    {full : Slice (SiteInput T)} (descriptor : full=(tab.interval arr p.point q.point).handle)
    (model : RoofSite T S D K p.point.1 q.point.1) :
    ∃ log : OpenLog tab p q full, log.work+log.ready.energy+(log.events.map (PhaseEvent.work W)).sum ≤
      before+7*fresh+2+37*(PhaseEvent.selections log.events).card+2*closedColumns (UpperChain D) p.toRight.1 q.toLeft.1 := by
  subst full
  obtain ⟨held,retained,cost⟩ := out.saved.keep_payloads out.frames
  have chosen := retained.origins
  have bank := cost.trans (congrArg List.sum (out.run.open_credits (fun _ => rfl)))
  let log : OpenLog tab p q (tab.interval arr p.point q.point).handle :=
    ⟨held,out.bands,out.work,out.run,out.events,out.recorded,out.geometry,out.produced,retained,chosen ▸ out.produced.kept⟩
  refine ⟨log,?_⟩
  change out.work+held.energy+(out.events.map (PhaseEvent.work W)).sum ≤ before+7*fresh+2+37*(PhaseEvent.selections out.events).card+2*closedColumns (UpperChain D) p.toRight.1 q.toLeft.1
  have num := out.geometry.streak_count held model
  have no := (out.geometry.on_streak held model).1
  have empty : (UpperChain T).countP (fun z => decide (PhaseEvent.outsideRecord out.events z))=0 := by simp [no]
  have ray := out.geometry.work_budget sharpWindows_tight (calls:=0) (by omega)
  change (out.events.map (PhaseEvent.work W)).sum+0≤2*closedColumns (UpperChain D) p.toRight.1 q.toLeft.1+2*(UpperChain T).countP (fun z => decide (PhaseEvent.outsideRecord out.events z))+16*out.events.length+1 at ray
  rw [empty] at ray
  have payload := out.split_charge
  omega

end DCH.Merger
