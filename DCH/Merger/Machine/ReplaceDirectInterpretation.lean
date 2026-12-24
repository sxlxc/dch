module

public import DCH.Merger.Machine.ReplaceDirectDecode
public import DCH.Merger.Machine.ReplaceTurnDepot

import Mathlib.Tactic

/-! Proof views of a live merger. Contact and seed reads use the two lanes and the shared list. There are no private station rows in the resident state. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

structure Interpretation (v : Model I d (I.side (!d)).toFinset) where
  naming : Point → ℕ
  faces : Point → EndRow
  guide : Stations.Guide
  tape : EdgeTape (UpperChain S) EdgeLabels
  cuts : Cabinet.View

namespace Interpretation
variable (witness : Interpretation v)

def slab : Slab I d where
  G := v.G
  K := v.K
  table := v.table
  prevTab := v.other
  low := v.arc.low
  high := v.arc.high
  whole := v.arc.main
  rev := v.arc.rev
  nameAt := witness.guide.names.atSite
  marks := witness.cuts.ms
  ranges := v.moving.store.ranges
  get := witness.cuts.get
  markAt := witness.cuts.mark
  labels := (UpperChain (discretize V v.G)).map v.moving.tags
  sta := witness.tape
  base := ColumnArray.build (UpperChain S) (upperChain_increasing S)
  valid := ColumnArray.valid_build (upperChain_increasing S)
  book := witness.guide.book
  ids := (UpperChain S).toArray.map v.loc
  aux := fingerView witness.guide.book witness.tape v.fixed.ports witness.cuts.thread
  start := 0
  rows := []
  selected := v.loc
  owners := Spine.sharedOwners (publicAt v.source.addr)
  faces := witness.faces

def storage := v.view (Spine.project v.links v.cache v.markers v.arc.high.point witness.naming v.loc witness.faces)

structure Valid : Prop where
  rank : Spine.Ranks S witness.naming
  contacts : witness.guide.contacts=v.moving.ports
  tape : Switch.AtSource v.source.heap (cells (!d) v.source.A v.source.B) witness.tape
  rows : RowViews S v.K witness.cuts.thread
  fields : Spine.Projection v.arc.main witness.storage.leads v.links d v.loc (publicAt v.source.addr)
    witness.faces witness.guide.book witness.slab.nameAt
  rep : Presented v.source witness.slab witness.storage witness.guide

end Interpretation

end Direct

end DCH.Merger.Physical.PaperReplace
