module
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.RimBridge
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.HitBridge
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.LocalityBridge
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.RenewalBridge
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.CoverageBridge
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.FeeConstants

@[expose] public section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge

#print axioms rimRows_of_splice
#print axioms arcs_of_splice
#print axioms pairs_perm
#print axioms pairs_append
#print axioms occupied_filter_add
#print axioms slotHits_length
#print axioms hitBalance_of_local_delta
#print axioms SpineBack.Stretches.append
#print axioms SpineBack.Stretches.of_band_partition
#print axioms stretches_of_window
#print axioms covered_of_spaced_stretches
#print axioms covered_of_archive_fields
#print axioms locality_of_bounds
#print axioms locality_of_covers
#print axioms certificate_origin_injective
#print axioms fields_eq_of_origins
#print axioms gapFrame_of_local_window
#print axioms gapFrame_of_bracketing_markers
#print axioms LocalGapWindow.frame
#print axioms bandCoverage_of_local_window
#print axioms bandCoverage_of_archive_fields
#print axioms renewal_of_bands
#print axioms renewal_eventually_of_bands
#print axioms former_of_unedited_side
#print axioms former_of_unchanged_chain
#print axioms FringeSurvival.survivor
#print axioms coverage_of_fringe_split
#print axioms spineFees_of_components
#print axioms fee_slack
#print axioms spineFees_of_budget
#print axioms basePrice_floor
#print axioms fixedSlack_floor
#print axioms fee_budget_at_unit_scale
#print axioms consumedBudget_floor

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
