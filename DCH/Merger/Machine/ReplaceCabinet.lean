module

public import DCH.Merger.Machine.ReplaceGuardViews

/-! The same data type before and after a replacement. The stationary source X is an index so its tape and candidate table are shared across calls. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}
  {sta : EdgeTape (UpperChain X) EdgeLabels} {archive : IndexedArchive table other K}

open Stations
variable {book : StationStore} {idx : Seeds}
local notation "oldNames" => Stations.directory d u.selected u.owners u.faces
local notation "nextNames" => Stations.directory d u.selected a.owners a.faces

variable {front : SourceFace.Slots} {call : TimeM ℕ StationStore}

open Set
variable {old now : GuideFields} {stamp : TimeM ℕ GuideFields} {cached : Stations.Guide}
local notation "lc" => Prod.fst (SiteEnd.point (RepairSlice.i (ExecutionBundle.slice r)))
local notation "rc" => Prod.fst (SiteEnd.point (RepairSlice.j (ExecutionBundle.slice r)))

variable {newFront newPorts : SourceFace.Slots}

structure Cabinet (I : Inputs) (d : Bool) (X : Finset Point) where
  image : SourceImage I
  table : CandidateTable X
  other : CandidateTable (I.side d).toFinset
  K : Finset Shortcut
  arc : IndexedArchive table other K
  store : CutStore
  start : ℕ
  selected : Point → ℕ
  tags : Point → EdgeNames
  fixed : Point → EdgeNames
  ports : SourceFace.Slots
  front : SourceFace.Slots
  sta : EdgeTape (UpperChain X) EdgeLabels
  idx : Seeds
  book : StationStore
  data : GuideFields

namespace Cabinet
variable {f : Cabinet I d X}

def Valid (f : Cabinet I d X) : Prop :=
  f.arc.Guarded (d:=d) f.store f.image f.start f.selected f.tags f.fixed f.ports f.front f.sta f.idx f.book f.data

def phi (f : Cabinet I d X) (csp : ℕ) := f.arc.guardPhi I d csp

def locateAt (f : Cabinet I d X) := locate f.image.es

def Interior (f : Cabinet I d X) (p lo hi : Point) : Prop :=
  (∃pre tail,I.side d=pre++p::tail ∧ pre.getLast?=some lo ∧ tail.head?=some hi) ∧
    f.arc.low.toRight.1≤lo.1 ∧ hi.1≤f.arc.high.toLeft.1

def Contact (f : Cabinet I d X) (lo hi : Point) : Prop :=
  SourceFace.Covered V f.arc.G lo.1 hi.1

theorem Valid.source (valid : f.Valid) : X=S :=
  valid.shelled.stationed.ported.tapes.base.main.housed.source

structure View where
  ms : List MarkedVertex
  get : Shortcut → CutGuard
  mark : ℕ → Option MarkedVertex
  thread : Point → Incident

/-- An interpretation of the stationary column and of the addressed input records.
All four varying arguments are logical views of the stored pointers and labels. -/
def slab (f : Cabinet I d S) (v : View) : Slab I d where
  search := some (f.arc.guide d f.selected f.book f.front f.data)
  G := f.arc.G
  K := f.K
  table := f.table
  prevTab := f.other
  low := f.arc.low
  high := f.arc.high
  whole := f.arc.forward
  rev := f.arc.reverse
  nameAt := (Stations.directory d f.selected f.arc.owners f.arc.faces).atSite
  marks := v.ms
  ranges := f.arc.ranges
  get := v.get
  markAt := v.mark
  labels := (UpperChain (discretize V f.arc.G)).map f.tags
  sta := f.sta
  base := ColumnArray.build (UpperChain S) (upperChain_increasing S)
  valid := ColumnArray.valid_build (upperChain_increasing S)
  book := f.book
  ids := (UpperChain S).toArray.map f.selected
  aux := fingerView f.book f.sta f.ports v.thread
  start := f.start
  rows := f.arc.rows
  selected := f.selected
  owners := f.arc.owners
  faces := f.arc.faces

variable {f₀ : Cabinet I d (I.side (!d)).toFinset}

theorem Valid.readable (valid : f₀.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃v : View,(f₀.slab v).Resident f₀.image ∧ RowViews S f₀.K v.thread := by
  have line := valid.shelled.stationed
  have orig := line.ported
  have back := orig.tapes.base
  have main := back.main
  have h := main.housed
  obtain ⟨thread,rows,fingers⟩ := line.fingers gp ex
  obtain ⟨ms,get,mark,marks,hit⟩ := main.views
  refine ⟨⟨ms,get,mark,thread⟩,⟨h.links,h.eqs,marks,hit,?_,h.registry,h.marked,
    IndexedArchive.Guarded.lookup valid,fun _ => rfl,⟨back.localCut,main.spaced,back.reverse,back.crossings,
      back.accounted⟩,h.inner,line.line,rfl,fingers,orig.source⟩,rows⟩
  exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr orig.tapes.forward)

end Cabinet

end DCH.Merger.Physical.PaperReplace
