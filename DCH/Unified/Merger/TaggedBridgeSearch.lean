module

public import DCH.Unified.Merger.TaggedBridgeSearch.Sound
public import DCH.Unified.Merger.TaggedBridgeSearch.Bypass
public import DCH.Unified.Merger.TaggedBridgeSearch.Head
public import DCH.Unified.Merger.TaggedBridgeSearch.Splice
public import DCH.Unified.Merger.TaggedBridgeSearch.RoundTrip
public import DCH.Unified.Merger.TaggedBridgeSearch.Lane

/-!
# Pointer bridge search with reverse locators

Use `PtrChainTagged h addr tag ⟨A, jump⟩` for the symbolic chain `A` with
directed bypasses `jump`. Field 7 holds `tag i` and fields 8 and 9 are nil.
Erasure is a proof projection. Search runs on the original tagged heap.

Construction follows locator field 1 and reads the point cache through
field 2. Register 0 supplies the first locator and register 10 returns the
search head. Reclamation takes the head in register 0. For a local splice,
registers 0 and 1 delimit the half-open range to release before installing
the bounded patch. Replacement tags are indexed from zero within the patch.

`resolveContactRoutine` takes a contact pointer already loaded from the
queue record or returned by search. One read retrieves the locator.
-/
