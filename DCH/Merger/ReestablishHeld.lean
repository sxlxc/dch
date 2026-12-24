module

public import DCH.Merger.ReestablishHybrid
public import DCH.Merger.ReestablishHeldCore
import Mathlib.Tactic

/-! One persistent reverse archive admits both ordinary saved array
queries and a suspended three-block join. Appending independently
repaired subarchives preserves the exact splitter potential. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray TreeSplitter Overlay
variable {S T : Finset Point} {K : Finset Shortcut} {table : CandidateTable T}
local notation "End" => SiteEnd T S K
local notation "C" => PointCertificate T S K

theorem JoinedArm.held_origins {p q : C} {full : Slice (SiteInput T)} (arm : JoinedArm table p q full) :
    ∃ ready : HeldSites table (.selected p) (.selected q), ready.energy=(arm.bands.map StoredBand.credit).sum ∧ ready.origins=storedOrigins arm.bands := by
  obtain ⟨ready,bank,orig⟩ := arm.saved.held_origins arm.frames
  exact ⟨ready,bank.trans (congrArg List.sum (arm.run.open_credits (fun _ => rfl))),orig⟩

theorem JoinedArm.held {p q : C} {full : Slice (SiteInput T)} (arm : JoinedArm table p q full) :
    ∃ ready : HeldSites table (.selected p) (.selected q), ready.energy=(arm.bands.map StoredBand.credit).sum := by
  obtain ⟨ready,bank⟩ := arm.saved.held arm.frames
  exact ⟨ready,bank.trans (congrArg List.sum (arm.run.open_credits (fun _ => rfl)))⟩

end DCH.Merger
