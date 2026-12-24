module
public import DCH.Unified.Merger.SpineCore.Creation
public import DCH.Unified.Merger.SpineCore.Create
public import DCH.Unified.Merger.SpineCore.Reclaim
public import DCH.Unified.Merger.SpineCore.Edit
public import DCH.Unified.Merger.SpineCore.Locate

/-!
A zero-row overlay for the two plain archives. The adjacent fields of
a crossing are optional at the two ends of the spine. `no_total_creation`
proves that demanding two non-null neighbors at every owner is impossible
even with empty input packets. `createSpineCore_runs` initializes the
boundary-aware overlay in place after core creation.

`Extract.extraction_of_edit` relates two machine phases to a common
historical slab. The first reads the pivot, its neighbors, incident owners
and contact pins. The second takes the first cell and exclusive stop in
ports 5 and 6 and unlinks that interval.

`locateAndExtractSlab_runs` supplies both addresses internally. It starts
at the pivot's contact. A clipped pivot uses the pin of the first vertex
clipped by its cut. At most five cells end between this contact and the
pivot. Each outward search tests at most 24 slab cells and one exterior
cell.
The exterior test recovers an inside guard even when the neighboring
vertex lies in a reversed stretch. The saved addresses determine the
same typed rows at every sufficiently small perturbation.
-/
