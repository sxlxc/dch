module

public import DCH.Merger.Machine.ReplaceDualCall
public import DCH.Merger.Machine.ReplaceStartRead

/-! A call from the saved splice state. The acquisition query preserves
the heap. The two pointer results are saved across initialization of
the bridge workspace. The clipped tape and all scan data are local outputs. -/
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

variable {mode : Option Stations.Guide}
local notation "threads_" => GuardInput (I:=I) (d:=d) was root l r A B es whole nameAt leftAnchor rightAnchor mode
local notation "stored_" => SlabIndex (I:=I) (d:=d) whole rv
local notation "bracketed_" => Bracketed post whole nameAt leftAnchor rightAnchor
variable {clip : ClipEntry post v G ms labels finger}
  {k : Mem} {part : whole.Local c e}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
local notation "box_" => Cursor.collect (ApplyShortcuts.LabelPass.cursor (ClipEntry.clip clip))
  (Prod.fst (SiteEnd.point c)) (Prod.fst (SiteEnd.point e))
local notation "entry_" => entryWork box_ L.length

variable {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
  {base : ColumnArray (UpperChain (I.side (!d)).toFinset)} {book : StationStore} {ids : Array ℕ}
  {aux : ReverseFingers} {start : ℕ} {priorRows : List SiteRow} {selected : Point→ℕ}
  {owners : Point→OwnerPair} {faces : Point→EndRow} {P : Set ℕ} {D : Set Point} {loc inc : Point→ℕ}
local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "registry_" => FaceRegistry post v room dir addr faces G
local notation "reserved_" => IncidenceSpace post room P D loc inc
local notation "orig_" => guardOf d selected owners
local notation "oldPort" => endPort orig_ (publicEvent owners) faces
local notation "prior_" => MarkedSites v.heap faces (publicEvent owners) orig_ whole start priorRows P D loc inc d
local notation "stations_" => StationLine book nameAt oldPort whole
local notation "reversed_" => ReverseFingers.Valid aux (cells (!d) A B) faces S V G K
local notation "packetArray_" => SpliceView.Valid.packetArray (SplicePost.valid post) back

/-- The 32 extra steps save and restore the fixed live registers
around the read-only guard query and pass the frame to the scan. -/
def beginWork (box : Buffer) (len clip : ℕ) := startWork box len clip+32

def interiorRun (record : Router → SourceStream → Prop) (post : SplicePost was t I d p L root l r A B es xs slots) (v : Mem)
    (mode : Option Stations.Guide) (ms : List MarkedVertex) (labels : List EdgeNames)
    (finger : Reestablish.Cursor (UpperChain (discretize V G)) post.view.old.1)
    (book : StationStore) (ids : Array ℕ) (nameAt : Old → ℕ)
    (sta : EdgeTape (UpperChain S) EdgeLabels) (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x)
    (back : ColumnArray (UpperChain T)) (nextTab : CandidateTable T) (aux : ReverseFingers)
    (faces : Point→EndRow) (leftAnchor rightAnchor : Point) {whole : Sites table a b} (part : whole.Local c e)
    (rv : Opposite (K:=K) prevTab whole.bands)
    (built : List (HeldSegment S K nextTab)) (res : CallResult (StreamState d)) : Prop :=
  ∃ (clip : ClipEntry post v G ms labels finger) (k : Mem) (array : ColumnArray (UpperChain U))
    (out : CallResult (StreamState d)),
    StartRead post whole nameAt clip mode k c e array ∧
    dualRun book ids k leftAnchor rightAnchor sta clip.renew.out.tape base valid part.live array
      K nextTab aux (post.valid.packetArray back) post.view rv.blocks (aux.guard faces) built t v d out record ∧
    res=chargePass v.size (beginWork (clip.clip.cursor.collect c.point.1 e.point.1) L.length clip.work) out

theorem start_budget {previous scale : ℕ} (bound : previous≤scale*(1+L.length)) (clip : clip_) (box : Buffer) :
    previous+beginWork box L.length clip.work≤(scale+1164)*(entryWork box L.length+1+L.length) := by
  have charge := clip.charged.1
  rw [Nat.add_mul]
  refine Nat.add_le_add (bound.trans (Nat.mul_le_mul_left scale (by omega))) ?_
  unfold beginWork startWork
  omega

def interiorScratch (I : Inputs) (d : Bool) (entry effort len : ℕ) :=
  entry+191*len+1164+dualScratch I d entry effort len

theorem start_space (clip : clip_) (box : Buffer) (effort : ℕ) :
    beginWork box L.length clip.work+dualScratch I d (entryWork box L.length) effort L.length≤
      interiorScratch I d (entryWork box L.length) effort L.length := by
  have charge := clip.charged.1
  unfold interiorScratch beginWork startWork
  omega

end DCH.Merger.Physical.PaperReplace
