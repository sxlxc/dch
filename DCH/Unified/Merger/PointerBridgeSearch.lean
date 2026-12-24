module

public import DCH.Unified.Merger.PointerBridgeSearch.Sound
public import DCH.Unified.Merger.PointerBridgeSearch.Head

/-!
# Pointer-only bridge search

`PtrChainStored` uses tagged points, adjacency and directed shortcuts.
`PtrWindow.ofWindow` encodes the mathematical half-open interval by two
exclusive pointer fences. A missing fence is nil. For a full chain both
fences are nil.

`ptrBridgeSearchRoutine` takes the two cursors in `rU`, `rV`, the separator in
`rZ` and the four fences in `rULo`, `rUHi`, `rVLo`, `rVHi`. All scratch registers
may start with arbitrary values. `ptrBridgeSearchRoutine_sound_uniform` gives
one read-only run and the eventual geometric guarantee. `searchLoop_runs`
records its symbolic departures in a proof-only `DepartureTrace`.

`ptrChain_local_splice` bounds the row edits for a replacement, including
explicit shortcut repairs. `ptrChain_set_bypass` and `ptrChain_drop_head`
give single-field updates.
-/
