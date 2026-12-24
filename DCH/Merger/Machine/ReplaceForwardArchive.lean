module

public import DCH.Merger.CreateRetainVolume
public import DCH.Merger.Machine.ReplaceForwardImage

/-! The directed archive portion of a represented merger, including the installed cuts. It is the same type before and after an edit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

structure IndexedArchive {X Y : Finset Point} (table : CandidateTable X) (other : CandidateTable Y)
    (K : Finset Shortcut) where
  G : Finset Shortcut
  low : SiteEnd X Y G
  high : SiteEnd X Y G
  forward : Sites table low high
  reverse : Opposite (K:=K) other forward.bands
  ranges : List CutGuard
  edge : Fields
  rows : List SiteRow
  owners : Point→OwnerPair
  faces : Point→EndRow

variable {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y} {K : Finset Shortcut}
  {t : CandidateTable (I.side d).toFinset}

noncomputable def IndexedArchive.volume (a : IndexedArchive table other K) :=
  ArchiveSpace.volume a.forward a.reverse

noncomputable def IndexedArchive.phi (I : Inputs) (d : Bool) (a : IndexedArchive table other K) (csp : ℕ) :=
  forwardPotential I d a.forward.selected (a.reverse.selections.image PointCertificate.origin)
    a.forward.energy a.reverse.energy csp

structure IndexedArchive.Rep (a : IndexedArchive table t K) (s : SourceImage I) (start : ℕ)
    (selected : Point→ℕ) : Prop where
  housed : Housed s d a.forward start a.rows selected a.owners a.faces
  active : ∀k∈a.G,k.effective V
  apart : (a.G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V))
  index : Extents V a.G a.ranges
  links : Incidences a.ranges a.edge
  spaced : SpliceView.SpacedOn V a.G (fields a.forward.certs a.forward.equalities) (forwardZone X V a.G)

noncomputable def Slab.archive (u : Slab I d) (edge : Fields) : IndexedArchive u.table u.prevTab u.K :=
  ⟨u.G,u.low,u.high,u.whole,u.rev,u.ranges,edge,u.rows,u.owners,u.faces⟩

theorem Slab.Resident.indexed (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners) (inc : Incidences u.ranges edge) :
    (u.archive edge).Rep (d:=d) s u.start u.selected :=
  ⟨resident.housed placement,resident.marks.geometry.effective,resident.marks.geometry.separate,
    resident.marks.extents,inc,resident.spacing.forward⟩

noncomputable def RepairTrace.Connected (r : RepairTrace x) (edge : Fields) (tags : Point→EdgeNames)
    (after_ : IndexedArchive u.table x.next u.K) : Prop :=
  let cuts := (r.fwd edge tags).state.2
  (∃left middle right,Placed (forwardZone S T u.G) r.slice.edit.markers (r.slice.edit.runGaps r.region)
    r.slice.i.toRight.1 r.slice.j.toLeft.1 r.updatedRanges left middle right cuts ∧
    after_.ranges=left++cuts.1.2++right ∧
    after_.G=wings left right ∪ cuts.1.1.family) ∧
  after_.edge=cuts.2 ∧
  after_.reverse.blocks=r.slice.reverse.blocks ∧
  after_.reverse.ends=r.slice.reverse.ends ∧
  after_.forward.rowKeys=r.slice.forward.rowKeys ∧
  after_.low.toRight=r.slice.a.toRight ∧ after_.high.toLeft=r.slice.b.toLeft ∧
  after_.volume=ArchiveSpace.volume r.slice.forward r.slice.reverse ∧
  (∀c,after_.phi (J) d c=r.nextPotential c) ∧
  ownerKey after_.low=ownerKey r.slice.a ∧ r.Recovered after_.owners after_.faces ∧
  Historical.Preserves S T u.G after_.G (fields r.slice.forward.certs r.slice.forward.equalities) ∧
  after_.forward.slots=r.slice.forward.slots

end DCH.Merger.Physical.PaperReplace
