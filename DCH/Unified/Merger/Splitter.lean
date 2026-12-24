module

public import DCH.Unified.Merger.Splitter.FullQuery

/-!
# Physical splitter (Theorem 21)

The empty handle is nil. A live header selects the single-tree cursor or
the joined packet cursor. Unwrapping releases the header, and only a pause
allocates a replacement. Both paths return open trees sharing the pivot
value in distinct leaves.

A single tree carries the search reserve and an allowance for the final
logarithmic cut. A joined splitter keeps the exterior trees separate.
Each right turn consumes a fresh row and its insertion credit. The valid
bracket forces a terminal probe when the packet is exhausted.
-/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter

/-- A framed, amortized implementation of the protected splitter. -/
def physSplitter : DCH.Unified.Merger.CertRefine.PhysSplitterContract where
  C := Full.cap
  positive := lt_of_lt_of_le (by decide : 0 < 1000) Full.cap_min
  scale := Full.scale
  scale_pos := Full.scale_pos
  closed := Full.closed
  close := Full.close
  join := Full.join
  query := Full.query
  reclaim := Full.reclaim
  space := Full.space
  sorted := Full.sorted
  close_runs := Full.close_runs
  join_runs := Full.join_contract
  query_runs := Full.query_runs
  reclaim_runs := Full.reclaim_runs

end DCH.Unified.Merger.Splitter
