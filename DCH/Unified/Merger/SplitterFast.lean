module

public import DCH.Unified.Merger.SplitterFast.Contract

/-!
# Rank-free protected splitter

The header saves the root and fingers in fields 0–2, the cursor in 3–7,
a packet pointer in 8 and the variant in 9. The single-tree cursor starts
at the two bottom hosts. Its two guards are rechecked after every resume.
A node inspection uses its middle separator and at most one other slot.
The tree and both fingers stay in place until a successful cut.

The logical heights and indices in the search proof never enter the machine.
The size reserve is deposited on open operations. Closing a nonempty tree
transfers it unchanged, and the empty handle owns no rows or potential.
The joined variant keeps both trees and the packet separate. Its two-way
boundary test records only which side holds the pivot.
-/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast

/-- The physical protected splitter with a common potential for all calls. -/
def fastSplitter : FastSplitterContract where
  C := cap
  positive := lt_of_lt_of_le (by decide : 0 < 1000) cap_min
  scale := scale
  scale_pos := Splitter.Full.scale_pos
  scale_spec := rfl
  openPhi := openPhi
  openPhi_spec := rfl
  openPhi_nil := openPhi_nil
  openPhi_le_linear := openPhi_le_linear
  build_le := by unfold cap;omega
  change_le := by unfold cap;omega
  closed := closed
  close := close
  join := join
  query := query
  reclaim := reclaim
  space := space
  sorted := sorted
  closed_empty := closed_empty
  close_constant := close_constant
  close_runs := close_runs
  join_runs := join_runs
  query_runs := query_runs
  reclaim_runs := reclaim_runs
  ofList := Splitter.ofListRoutine
  extendLeft := extendLeft
  extendRight := extendRight
  deleteMin := deleteMin
  deleteMax := deleteMax
  reclaimOpen := Splitter.reclaimOpenRoutine
  ofList_fast_runs := ofList_fast_runs
  extendLeft_fast_runs := extendLeft_fast_runs
  extendRight_fast_runs := extendRight_fast_runs
  deleteMin_fast_runs := deleteMin_fast_runs
  deleteMax_fast_runs := deleteMax_fast_runs
  reclaimOpen_fast_runs := reclaimOpen_fast_runs

end DCH.Unified.Merger.SplitterFast
