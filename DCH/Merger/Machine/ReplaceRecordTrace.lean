module

public import DCH.Merger.Machine.ReplacePacketReturn

/-! The crossing bindings used in the feed and the exact archive they produced. Keep the source of every address through publication. -/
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


variable {x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))} {phaseWork : ℕ}
  {P : Set ℕ} {pub : Point→EndRow} {oldRows : List SiteRow} {stop : Word}

variable {owners : Point→OwnerPair} {edges : Point→Proposal} {items : Point→Binding} {cost : ℕ} {u : Mem}
local notation "inner_" => interior patch.window.live
local notation "prev_" => patch.old.localPart.live
local notation "change_" => finiteTags (J) \ finiteTags I

local notation "cur_" => headTo stop oldRows
local notation "known_" => knownOwners I owners
local notation "batch_" => BatchResult d cur_ stop s inner_ edges known_ u items cost

local notation "ran_" => BatchResult d cur_ stop v inner_ edges known_ u items cost
local notation "result_" => crossReturn t u
local notation "updated_" => publishedPairs I owners items
local notation "pub_" => publicEvent updated_

variable {selected : Point→ℕ} {start : ℕ} {priorRows : List SiteRow} {faces : Point→EndRow}
  {D : Set Point} {loc inc : Point→ℕ}
local notation "prior_" => MarkedSites v.heap faces (publicEvent owners) (guardOf d selected owners) whole start priorRows P D loc inc d
local notation "guards_" => guardOf d selected updated_
local notation "active_" => first::after_.records
local notation "right_" => patch.window.live.rightCrossings
local notation "keys_" => patch.low::patch.window.live.records

local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "orig_" => guardOf d selected owners
local notation "protected_" => ent.ProtectedEvents dir addr
local notation "freshIds_" => batchIds known_ items inner_
local notation "private_" => post.archivePrivate room dir addr pub_

local notation "lo_" => Prod.fst patch.old.low.point
local notation "hi_" => Prod.fst patch.old.high.point
local notation "live_" => patch.window.live
local notation "updates_" => updatedFaces lo_ hi_ faces (faceMap items)
local notation "hull_" => post.chain false++post.chain true

local notation "registry_" => FaceRegistry post v room dir addr faces G

local notation "reserved_" => IncidenceSpace post room P D loc inc
local notation "marks_" => Marks v.heap P (publicEvent owners) (patch.old.localPart.live.records.map ownerKey) oldRows
local notation "outputs_" => ent.Boundaries result_ dir addr pub_

local notation "a₀" => Prod.fst patch.low.point
local notation "a₁" => Prod.fst patch.high.point
local notation "oldPort" => endPort orig_ (publicEvent owners) faces
local notation "newPort" => endPort guards_ pub_ updates_
local notation "fetch_" => sourceRef orig_ (publicEvent owners) faces edges a₀ a₁
local notation "answers_" => requestAt a₀ a₁ (fun q => Binding.out (items q))
local notation "enq_" => List.map (fun q => Binding.out (items q)) inner_
local notation "jobs_" => List.map (Draft.args guards_ pub_) (drafts updates_ live_)
local notation "packets_" => List.map (packetBand fetch_) patch.window.live.bands
local notation "src_" stream => packetStream fetch_ (PhaseStream.margins stream) (PhaseStream.raw stream)

local notation "batchOut_" => Batch.mk (guards_ (ownerKey patch.low)) (guards_ (ownerKey patch.high)) jobs_
local notation "z_" => List.length patch.window.live.records
local notation "m_" => List.length patch.old.localPart.live.records
local notation "innerLen" => List.length inner_


structure RecordTrace (patch : ArchivePatch part after_ n) where
  oldRows : List SiteRow
  stop : Word
  cross : Mem
  items : Point→Binding
  cost : ℕ
  edges : Point→Proposal
  plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch
  fed : Mem

variable {h : Storage}
local notation "trace_" => RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch

structure RecordTrace.Valid (tr : trace_) (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (start : ℕ) (priorRows : List SiteRow) (selected : Point→ℕ) (owners : Point→OwnerPair)
    (faces : Point→EndRow) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (h : Storage) : Prop where
  pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (tr.edges q)
  hit : ∀q∈inner_,(tr.edges q).edges.Meets q.1
  resolve : BatchResult d (headTo tr.stop tr.oldRows) tr.stop v inner_ tr.edges
    (knownOwners I owners) tr.cross tr.items tr.cost
  old : tr.plan.faces=faces
  fresh : tr.plan.nextFaces=updatedFaces lo_ hi_ faces (faceMap tr.items)
  public_ : tr.plan.pub=publicEvent (publishedPairs I owners tr.items)
  ids : tr.plan.owner=guardOf d selected (publishedPairs I owners tr.items)
  base : tr.plan.start=start
  bracket : lo_<tr.plan.left.1 ∧ tr.plan.right.1<hi_
  reserve : IncidenceSpace post room tr.plan.P tr.plan.D tr.plan.loc tr.plan.inc
  layout : QueueLayout tr.plan post room dir addr priorRows
  feed : FeedFrame (prime (crossReturn t tr.cross) (tr.plan.owner (ownerKey patch.low))
    (tr.plan.owner (ownerKey patch.high))) tr.fed (targets tr.plan.owner (drafts tr.plan.nextFaces patch.window.live))
  result : GuardReturn tr.plan tr.fed priorRows post room dir addr h

def Reissued (patch : ArchivePatch part after_ n) (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (start : ℕ) (priorRows : List SiteRow) (selected : Point→ℕ) (owners : Point→OwnerPair)
    (faces : Point→EndRow) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (h : Storage) :=
  ∃tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch,
    tr.Valid post v start priorRows selected owners faces room dir addr h

/-- A trace of the returned writer. The observed shell stream and
the public handles belong to the same crossing batch as the heap. -/
def RecordTrace.Wrote (tr : trace_) (image : Point → Proposal) (t : Mem)
    (res : CallResult (StreamState d)) :=
  tr.edges=image ∧ Sent (batchFor tr.plan) (crossReturn t tr.cross) d res

def Dispatched (image : Point → Proposal) (patch : ArchivePatch part after_ n)
    (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (start : ℕ) (priorRows : List SiteRow) (selected : Point→ℕ) (owners : Point→OwnerPair)
    (faces : Point→EndRow) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ)
    (res : CallResult (StreamState d)) :=
  ∃tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch,
    tr.Valid post v start priorRows selected owners faces room dir addr res.state.heap ∧
    tr.Wrote image t res

end DCH.Merger.Physical.PaperReplace
