module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Sheet
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Turn
import Mathlib.Tactic

/-! The stationary archive consists exactly of the pauses in the
physical tape. Marker rows and all reverse descriptors contribute none. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open DisjointCore Decode

def Entry.stationary : Entry → Option SiteData
  | .normal z _ => some z
  | _ => none

theorem filter_parked (ds : List Signal) :
    (ds.filterMap Entry.ofSignal).filterMap Entry.stationary = ds.filterMap Signal.parked := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | prior => exact ih
    | turn op => cases op <;> first | exact ih | exact congrArg (List.cons _) ih

theorem keep_parked (ds : List Signal) :
    (ds.filter Decode.keep).filterMap Signal.parked = ds.filterMap Signal.parked := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | prior => exact ih
    | turn op => cases op <;> first | exact ih | exact congrArg (List.cons _) ih

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
