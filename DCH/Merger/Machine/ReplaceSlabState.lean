module

public import DCH.Merger.CandidateEdit
public import DCH.Merger.Machine.ReplaceEntryMarked
public import DCH.Merger.Machine.ReplaceEntryBracket
public import DCH.Merger.Machine.ReplaceEntryClip
public import DCH.Merger.Machine.ReplaceInteriorCall

/-! Old merger data for one direction. A resident slab is independent of the next pivot, replacement packet and any intermediate heaps. -/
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

structure SourceImage (I : Inputs) where
  heap : Storage
  root : ℕ
  l : ℕ
  r : ℕ
  A : List Cell
  B : List Cell
  es : List Item
  room : Point→Bool→ℕ
  dir : ℕ
  addr : Tagged→ℕ
  rays : Ray→Option RayRow
  atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)
  slots : Bool→Point→Bool→Option ℕ

def SourceImage.links (s : SourceImage I) :=
  BridgeImage s.heap I s.root s.l s.r s.A s.B s.es s.room s.dir s.addr s.rays s.atlas

def SourceImage.cache (s : SourceImage I) :=
  EqualityFields s.heap s.room s.slots (fun g => cells g s.A s.B)

structure Slab (I : Inputs) (d : Bool) where
  search : Option Stations.Guide := none
  G : Finset Shortcut
  K : Finset Shortcut
  table : CandidateTable (I.side (!d)).toFinset
  prevTab : CandidateTable (I.side d).toFinset
  low : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G
  high : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G
  whole : Sites table low high
  rev : Opposite (K:=K) prevTab whole.bands
  nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ
  marks : List MarkedVertex
  ranges : List CutGuard
  get : Shortcut→CutGuard
  markAt : ℕ→Option MarkedVertex
  labels : List EdgeNames
  sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels
  base : ColumnArray (UpperChain (I.side (!d)).toFinset)
  valid : ∀x,base.Valid x
  book : StationStore
  ids : Array ℕ
  aux : ReverseFingers
  start : ℕ
  rows : List SiteRow
  selected : Point→ℕ
  owners : Point→OwnerPair
  faces : Point→EndRow

variable {s : SourceImage I} {u : Slab I d}

def Slab.Interior (u : Slab I d) (p lo hi : Point) :=
  InteriorEdit I d p lo hi u.G u.low u.high

def Slab.Repairable (u : Slab I d) (p lo hi : Point) :=
  u.Interior p lo hi ∧ (u.search≠none → SourceFace.Covered V u.G lo.1 hi.1)

theorem SourceImage.points (linked : s.links) (dir : Bool) :
    (cells dir s.A s.B).map Cell.point=UpperChain (I.side dir).toFinset := by
  obtain ⟨_,ready⟩ := linked.ready
  rw [←ready.legal.side_canonical]
  cases dir
  · exact ready.left
  · exact ready.right

structure Slab.Resident (u : Slab I d) (s : SourceImage I) : Prop where
  bridge : s.links
  eqs : s.cache
  marks : ApplyShortcuts.AddressIndex S V u.G u.marks u.ranges u.get
  pivots : MarkTable (cells d s.A s.B) u.marks u.markAt
  labels : List.Forall₂ (NamesAt (cells d s.A s.B)) (UpperChain (discretize V u.G)) u.labels
  rows : ArchiveRows s.heap I d s.root s.l s.r s.A s.B s.es s.room s.dir s.addr u.G u.start u.rows u.selected u.owners u.faces
  archive : MarkedSites s.heap u.faces (publicEvent u.owners) (guardOf d u.selected u.owners) u.whole
    u.start u.rows ((fun q => s.room q true) '' (I.points : Set Point)) I.points (locate s.es) (fun q => s.room q true) d
  threads : match u.search with
    | none => Nonempty (GuardThreads (I:=I) (d:=d) s.heap s.root s.l s.r s.A s.B s.es u.whole u.nameAt)
    | some g => g.Valid u.whole (cells d s.A s.B) u.nameAt
  identity : ∀g,u.nameAt (.equality g)=(u.faces g.point).addr
  spacing : SlabIndex (I:=I) (d:=d) u.whole u.rev
  inner : InteriorDomain S V u.low.point u.high.point
  stations : StationLine u.book u.nameAt (endPort (guardOf d u.selected u.owners) (publicEvent u.owners) u.faces) u.whole
  fixed : u.ids=(UpperChain S).toArray.map u.selected
  fingers : ReverseFingers.Valid u.aux (cells (!d) s.A s.B) u.faces S V u.G u.K
  tape : OriginTape (cells (!d) s.A s.B) u.sta

theorem Slab.Resident.guard_input (resident : u.Resident s) (inside : u.Repairable p lo hi) :
    GuardInput (I:=I) (d:=d) s.heap s.root s.l s.r s.A s.B s.es u.whole u.nameAt lo hi u.search := by
  have access := resident.threads
  cases h : u.search with
  | none =>
    rw [h] at access
    exact access
  | some g =>
    rw [h] at access
    exact ⟨access,SourceImage.points resident.bridge d,resident.inner,⟨_,resident.marks.extents⟩,
      inside.2 (by simp [h])⟩

theorem Slab.Resident.memory (h : u.Resident s) (gp : GeneralPosition I.points) (ex : exclusive I) :
    ArchiveSpace.volume u.whole u.rev≤12*(I.left.length+I.right.length) := by
  obtain ⟨both,apart⟩ := input_geometry I d gp ex
  exact (ArchiveSpace.linear u.whole u.rev both apart h.marks.geometry.localCut h.spacing.reverseCuts h.inner 125).1.trans
    (Nat.mul_le_mul_left _ (source_count I d))

end DCH.Merger.Physical.PaperReplace
