module

public import DCH.Merger.Machine.ReplaceDirectPayment
public import DCH.Merger.SearchSpineProjection

import Mathlib.Tactic

/-! Resident merger fields. Both directions use the same spine and source heap. The mathematical archive interprets the slots and source labels. -/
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

structure Model (I : Inputs) (d : Bool) (X : Finset Point) where
  source : SourceImage I
  table : CandidateTable X
  other : CandidateTable (I.side d).toFinset
  G : Finset Shortcut
  K : Finset Shortcut
  arc : Archive table other G K
  moving : Switch.Lane
  fixed : Switch.Lane
  links : ReversePatch.Links.Store
  pins : Spine.PinTables
  markers : Spine.Markers
  cache : Spine.Cache

namespace Model
variable {X : Finset Point} (w : Model I d X)

def loc := locate w.source.es

def phi (csp : ℕ) :=
  balance I d w.arc.main.selected (w.arc.rev.selections.image PointCertificate.origin)
    w.arc.main.energy w.arc.rev.energy csp (Spine.credit w.arc.main w.arc.rev)

def Interior (p lo hi : Point) : Prop :=
  (∃pre tail,I.side d=pre++p::tail ∧ pre.getLast?=some lo ∧ tail.head?=some hi) ∧
    w.arc.low.toRight.1≤lo.1 ∧ hi.1≤w.arc.high.toLeft.1

def Contact (lo hi : Point) := SourceFace.Covered V w.G lo.1 hi.1

structure Valid : Prop where
  fixedSet : X=S
  bridge : w.source.links
  eqs : w.source.cache
  bounded : w.source.heap.keys.card≤footprintBound I
  ready : Exchange.Ready w.arc.main w.arc.rev
  moving : w.moving.Valid (cells d w.source.A w.source.B) V w.G
  fixed : w.fixed.Valid (cells (!d) w.source.A w.source.B) X w.K
  live : Spine.Resident w.links w.arc.main w.arc.rev
  pins : Spine.Anchored w.arc.main w.arc.rev w.pins
  seen : Spine.Labelled w.arc.main w.markers (publicAt w.source.addr)
  indexed : Spine.Cached d w.links w.cache w.arc.main w.arc.rev

def view (leads : Spine.Leads) : StorageView :=
  ⟨w.links,w.pins,w.markers,w.cache,leads⟩

variable (v : Model I d (I.side (!d)).toFinset)

def panel : Switch.Panel I d :=
  ⟨Switch.layout v.source,v.source.heap,v.table,v.other,v.G,v.K,v.arc.low,v.arc.high,
    v.arc.main,v.arc.rev,v.moving,v.fixed⟩

theorem Valid.panel {v : Model I d (I.side (!d)).toFinset} (ok : v.Valid) :
    v.panel.Valid :=
  ⟨Switch.sources ok.bridge,ok.ready,ok.moving,ok.fixed⟩

end Model

end Direct

end DCH.Merger.Physical.PaperReplace
