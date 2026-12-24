module

public import DCH.Merger.Machine.StationNames

/-! Obtain the stationary source pointer for each new site. The two boundary cases reuse their station seeds, and an internal crossing reads the same proposal as the public face writer. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}


variable {start : ℕ} {priorRows : List SiteRow} {selected : Point→ℕ} {owners : Point→OwnerPair} {faces : Point→EndRow}
variable {tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch} {h : Storage}
local notation "traced_" => RecordTrace.Valid tr post v start priorRows selected owners faces room dir addr h
local notation "trOwners" => publishedPairs I owners (RecordTrace.items tr)
local notation "trFaces" => WindowPlan.nextFaces (RecordTrace.plan tr)
local notation "trPublic" => publicEvent trOwners
local notation "trGuards" => guardOf d selected trOwners

open Stations Cslib.Algorithms.Lean
variable {book : StationStore} {idx : Seeds}
local notation "oldN" => Stations.directory d selected owners faces
local notation "nextN" => Stations.directory d selected trOwners trFaces
local notation "a₀" => Prod.fst patch.low.point
local notation "a₁" => Prod.fst patch.high.point
local notation "orig_" => guardOf d selected owners
local notation "fetch_" => sourceRef orig_ (publicEvent owners) faces (RecordTrace.edges tr) a₀ a₁
local notation "answers_" => requestAt a₀ a₁ (fun q => Binding.out (RecordTrace.items tr q))
local notation "inner_" => EqualityIndex.interior patch.window.live
local notation "oldLine" => StationLine book (Names.atSite oldN) (Names.port oldN) whole
local notation "newLine" store:max => StationLine store (Names.atSite nextN) (Names.port nextN) after_
local notation "lo_" => Prod.fst patch.old.low.point
local notation "hi_" => Prod.fst patch.old.high.point

theorem RecordTrace.Valid.station_crossing (run : traced_) (entry : BridgeEntry post prior v room)
    {g : EdgeEquality S T G} (m : g.point∈inner_) :
    CrossingImage post.chain (tr.edges g.point) g.point := by
  have ps := entry.scene.points (!d)
  rw [fixedSide] at ps
  have pair := run.pair _ m
  have hit := run.hit _ m
  refine ⟨pair,hit,g.height.trans ?_⟩
  cases d
  · exact (edge_roof (source_adjacent pair.right ps hit.1.2)
      ⟨hit.1.2.1.le,hit.1.2.2.le⟩).trans hit.2.1.symm
  · exact edge_roof (source_adjacent pair.left ps hit.1.1) ⟨hit.1.1.1.le,hit.1.1.2.le⟩

theorem old_boundary_seed (saved : oldLine)
    {g : EdgeEquality S T G} (m : SiteEnd.equality g∈patch.low::patch.window.live.records)
    (outside : ¬(a₀<g.point.1 ∧ g.point.1<a₁)) :
    Stations.Loaded S book oldN (.inr g.point) := by
  obtain ⟨left,_,right⟩ := saved.slice patch.old.localPart
  have low : Stations.Loaded S book oldN (ownerKey patch.low) := by
    rw [patch.lowOwner]
    exact Stations.loaded_iff.mpr left.last
  have high : Stations.Loaded S book oldN (ownerKey patch.high) := by
    rw [patch.highOwner]
    exact Stations.loaded_iff.mpr right.first
  change Stations.Loaded S book oldN (ownerKey (SiteEnd.equality g))
  rcases List.mem_cons.mp m with same|tail
  · rw [same];exact low
  have r := patch.window.live.record_range _ tail
  have eq : SiteEnd.equality g=patch.high :=
    SiteEnd.column_injective (r.2.eq_or_lt.resolve_right fun h => outside ⟨r.1,h⟩)
  rw [eq]
  exact high

theorem RecordTrace.Valid.seeds (run : traced_) (entry : BridgeEntry post prior v room)
    (saved : oldLine) (index : idx.Valid (post.chain (!d)) S selected)
    (z : SiteEnd S T G) (m : z∈patch.low::patch.window.live.records) :
    ∃seed,idx.seed v.heap book d (fetch_ z)=some seed ∧ Fits S seed (ownerKey z) := by
  cases z with
  | selected c => exact index.chosen _ c.rays.vertex
  | equality g =>
    by_cases inside : a₀<g.point.1 ∧ g.point.1<a₁
    · have hit : g.point∈inner_ := by
        rcases List.mem_cons.mp m with eq|later
        · exact (inside.1.ne (congrArg (fun z : SiteEnd S T G => z.point.1) eq.symm)).elim
        exact interior_of_lt (List.mem_filterMap.mpr ⟨_,later,rfl⟩) inside.2
      rw [source_inside _ _ _ _ g inside.1 inside.2]
      exact index.fresh (run.station_crossing entry hit) (entry.cross_payload (run.pair _ hit))
    rw [source_saved _ _ _ _ _ _ inside,←show Names.dataFor oldN (ownerKey (SiteEnd.equality g))=
      endPort orig_ (publicEvent owners) faces (SiteEnd.equality g) from rfl]
    exact from_book (old_boundary_seed saved m inside)

end DCH.Merger.Physical.PaperReplace
