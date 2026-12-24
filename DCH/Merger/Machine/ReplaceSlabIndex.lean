module

public import DCH.Merger.ReestablishArchiveSeparation
public import DCH.Merger.ReestablishReverseMarks
public import DCH.Merger.Machine.ReplaceGuardComplete
public import DCH.Merger.Machine.ReplaceClipEntry
public import DCH.Merger.Machine.ReverseDualRun

/-! Indexes used before the forward pass. Separate the persistent guard
threads and marker spacing from the two slots read on the current edit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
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
  {whole : Sites table a b}
  {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands}
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G
variable {ms : List MarkedVertex} {labels : List EdgeNames}
  {finger : Reestablish.Cursor (UpperChain (discretize (I.side d).toFinset G)) post.view.old.1}
  {nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)}
  {leftAnchor rightAnchor : Point} {csp : ℕ}
local notation "clip_" => ClipEntry post v G ms labels finger
local notation "owns_" => ApplyShortcuts.Rep S V G ms
local notation "oldLabels_" => List.Forall₂ (NamesAt (cells d A B)) (UpperChain (discretize V G)) labels

/-- Two directions of the guard thread and the links from the old
source cells. Each has a footprint disjoint from the splice. -/
structure GuardThreads (was : Storage) (root l r : ℕ) (A B : List Cell) (es : List Item)
    (whole : Sites table a b) (nameAt : Old → ℕ) where
  rows : Bool → List (GuardSeek.Row S V G)
  side : ∀g,GuardFingers.Side was g whole.certs whole.equalities (rows g) nameAt (cells d A B)
  away : ∀g z,z∈rows g → z.addr∉footprint root l r A B es
  off : ∀g z,z∈(side g).incidences → z.1∉footprint root l r A B es

structure SlabIndex (whole : Sites table a b) (rv : Opposite (K:=K) prevTab whole.bands) : Prop where
  reverseCuts : ∀k∈K,k.Local (upperClosure V) (upperClosure S)
  forward : SpliceView.SpacedOn V G (fields whole.certs whole.equalities) (forwardZone S V G)
  reverse : SpliceView.SpacedOn S K (fields rv.selections rv.crossings) (reverseZone S V G)
  crossings : ∀e : EdgeEquality S V G,e.point.1∈Set.Icc a.point.1 b.point.1
  accounted : ∀z∈fields rv.selections rv.crossings,z∈MarkerGap.selectedMarkers rv.selections ∨
    ∃e : EdgeEquality S V G,e.point=z

structure Bracketed (post : SplicePost was t I d p L root l r A B es xs slots) (whole : Sites table a b)
    (nameAt : Old → ℕ) (lo hi : Point) : Prop where
  left : post.view.leftEnd=some lo
  right : post.view.rightEnd=some hi
  slot : ∀g z,Capture.chosen post.view g=some z → Slot g whole nameAt z.1 (name (slots d p g))
  bracket : a.toRight.1≤lo.1 ∧ hi.1≤b.toLeft.1
  domain : ∀x∈Set.Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x

theorem input_geometry (I : Inputs) (d : Bool) (gp : GeneralPosition I.points) (ex : exclusive I) :
    GeneralPosition ((I.side (!d)).toFinset∪(I.side d).toFinset : Finset Point) ∧
    Disjoint (I.side (!d)).toFinset (I.side d).toFinset := by
  cases d
  · exact ⟨by simpa only [Inputs.points,Inputs.side,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Finset.union_comm] using gp,ex.symm⟩
  · exact ⟨gp,ex⟩

end DCH.Merger.Physical.PaperReplace
