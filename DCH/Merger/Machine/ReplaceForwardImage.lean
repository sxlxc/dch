module

public import DCH.Merger.CreateRetainArchive
public import DCH.Merger.Machine.ReplaceForwardCall

/-! Transfer the directory and the two equality slots to the renewed forward certificate without any heap walk. The rows publish the same keys and the same crossing pairs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {X Y : Finset Point} {G N : Finset Shortcut} {table : CandidateTable X} {a b : SiteEnd X Y G}
  {ss : Sites table a b} {start : ℕ} {rows : List SiteRow} {selected : Point→ℕ}
  {owners : Point→OwnerPair} {faces pub : Point→EndRow} {owner : SiteKey→ℕ} {h : Storage}
  {P : Set ℕ} {D : Set Point} {loc room : Point→ℕ} {E : Finset Point}

theorem EqualityIndex.MarkedSites.reclip
    (saved : MarkedSites h faces pub owner ss start rows P D loc room d)
    (cols : ∀z,(faces z).column=z.1)
    (keep : Historical.Preserves X Y G N E) (sub : ss.markerSet⊆E) :
    MarkedSites h faces pub owner (keep.sites ss sub) start rows P D loc room d := by
  have old := saved.resident
  have image : SiteImage (fun e => faces e.point) (keep.sites ss sub) rows := by
    rw [image_iff_keys,keep.keys]
    exact (image_iff_keys ss faces rows).mp old.image
  have names := old.directory.names
  have same : ((keep.site a (Historical.Preserves.head ss sub)::(keep.sites ss sub).records).map
      (fun e => owner (ownerKey e)))=((a::ss.records).map (fun e => owner (ownerKey e))) := by
    change List.map (owner ∘ ownerKey) _=List.map (owner ∘ ownerKey) _
    rw [←List.map_map,←List.map_map,List.map_cons,List.map_cons,keep.key,keep.records]
    rfl
  refine ⟨⟨image,⟨same.symm ▸ names,old.directory.initial,old.directory.links⟩,
    old.unique,old.data,?_⟩,saved.header,?_⟩
  · rw [image.physical_log (fun e => cols e.point),←old.image.physical_log (fun e => cols e.point)]
    exact old.incidence
  · rw [keep.records]
    exact saved.marks

variable {a' b' : SiteEnd X (I.side d).toFinset G} {archive : Sites table a' b'}
  {img : SourceImage I}

theorem Housed.reclip (old : Housed img d archive start rows selected owners faces)
    (keep : Historical.Preserves X V G N E) (sub : archive.markerSet⊆E) :
    Housed img d (keep.sites archive sub) start rows selected owners faces := by
  have eq := old.source
  subst X
  have reg := old.registry
  refine ⟨rfl,old.links,old.eqs,?_,old.placement,old.marked.reclip reg.cols keep sub,?_,keep.cuts⟩
  · exact ⟨reg.header,reg.sites,reg.located,reg.active,reg.pair,reg.cells,reg.idle,reg.separate,reg.unique,
      reg.cols,fun g => reg.edges (keep.original g),reg.stored,reg.privacy,reg.shells⟩
  · rw [keep.point,keep.point]
    exact old.inner

end DCH.Merger.Physical.PaperReplace
