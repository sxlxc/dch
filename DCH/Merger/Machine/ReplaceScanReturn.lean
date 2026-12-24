module

public import DCH.Merger.Machine.ReplaceScanRoute
public import DCH.Merger.Machine.ScanAttach

/-! Run the archived first-phase pass and publish its packets. All
costs including peak space refer to this one execution, starting with
the first alignment at the old left endpoint. -/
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

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {rv' : Opposite (K:=K) nextTab after_.bands}
  {entry csp : ℕ} {plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch}
local notation "bornLen" => Finset.card (finiteTags (I.replace d p L) \ finiteTags I)

variable {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize ((I.replace d p L).side d).toFinset G)) EdgeLabels}
  {base : ColumnArray (UpperChain (I.side (!d)).toFinset)}
  {route : Router} {headSeed : StationSeed} {seeds : List StationSeed}
local notation "valid_" => GuardedArray arr (Prod.fst (SiteEnd.point c)) (Prod.fst (SiteEnd.point e))
local notation "tapes_" => SourceTapes post.chain d sta mov
local notation "saved_" => StationSeed.Valid headSeed c ∧ List.Forall₂ StationSeed.Valid seeds part.live.records
local notation "read_" valid => readStream route sta mov base valid part.live arr headSeed seeds

local notation "savedRoute_" => SavedRoute (I:=I) (d:=d) (p:=p) (L:=L) route patch selected owners faces
local notation "phasePackets_" image:max stream:max => packetStream (sourceRef orig_ (publicEvent owners) faces image a₀ a₁)
  (PhaseStream.margins stream) (PhaseStream.raw stream)
local notation "scan_" via:max valid:max stream:max image:max => scanAt route via sta mov base valid part.live arr headSeed seeds (PhaseStream.raw stream) (phasePackets_ image stream) t v d

theorem Dispatched.charge {image : Point → Proposal} {res : CallResult (StreamState d)}
    (done : Dispatched image patch post v start priorRows selected owners faces room dir addr res)
    (k : ℕ) :
    Dispatched image patch post v start priorRows selected owners faces room dir addr (chargePass v.size k res) := by
  obtain ⟨tr,ok,where_,finish,writes,state,report,work,peak⟩ := done
  exact ⟨tr,ok,where_,finish,writes,state,report,work.trans (Nat.le_add_left _ _),
    peak.trans ((le_max_right _ _).trans (Nat.le_add_left _ _))⟩

/-- The postconditions carried through composition with the earlier
parts of Replace. The allowance counts scratch retained until return. -/
structure RepairResult (image : Point → Proposal) (run : CallResult (StreamState d) → Prop) (scratch : ℕ)
    (patch : ArchivePatch part after_ n)
    (post : SplicePost was t I d p L root l r A B es xs slots) (v : Mem) (start : ℕ) (priorRows : List SiteRow)
    (selected : Point→ℕ) (owners : Point→OwnerPair) (faces : Point→EndRow) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (res : CallResult (StreamState d))
    (loc : LocatorTable) : Prop where
  executes : run res
  renewed : post.Renewed res.state.heap room dir addr
  archive : ∃(plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) (w : Mem),
    w.size=v.size+(EqualityIndex.interior patch.window.live).length+3*bornLen ∧
    GuardReturn plan w priorRows post room dir addr res.state.heap
  transfer : Dispatched image patch post v start priorRows selected owners faces room dir addr res
  valid : loc.Valid (J)
  readable : ∀q∈(J).visible,(wideInterface (afterFeed d)).read res.state (loc.locate q)=some q
  points : ∀q∈(J).points,loc.locate q=post.loc q
  report : res.output=(I.report (J)).map loc.locate
  stable : ∀q∈I.visible,q∈(J).visible → loc.locate q=locate es q
  bases : (basesOf A B).update (basesOf (post.chain false) (post.chain true)) I d p (xs.map fun c => (c.point,c.base))
  retained : res.state.heap.keys.card+I.eventSet.card+5+(bankIds post.bank).length+
    bornLen+patch.old.localPart.live.records.length=
      v.size+(EqualityIndex.interior patch.window.live).length+3*bornLen+patch.window.live.records.length+(J).eventSet.card
  peak : res.peak≤scratch+v.size+packetHeap n patch.old.localPart.live.records.length patch.window.live.records.length
    (EqualityIndex.interior patch.window.live).length bornLen res.output.length

theorem WindowGeometry.return_scanned (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ent : BridgeEntry post prior v room) (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (bracket : lo_<x.left.1 ∧ x.right.1<hi_) (idx : index_) (rows : registry_) (space : reserved_) (before : prior_)
    (h : savedRoute_) {via : Router}
    (local_ : Router.Narrows S T G route via c.point.1 e.point.1) (tapes : tapes_) (valid : ∀x,base.Valid x)
    (stored : saved_) (ok : valid_) (init : SplitArray.potential arr.keys.size≤entry)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' entry phaseWork csp)
    (scale previous : ℕ)
    (bounded : previous≤scale*prefixVolume entry phaseWork patch.old.localPart.live.records.length
      patch.window.live.records.length L.length) :
    let scale' := streamScale (callbackScale (scale+9956))
    ∃(image : Point→Proposal),∃res loc, (∀q∈inner_,CrossingImage post.chain (image q) q) ∧
      RepairResult image (scan_ via valid stream image) (60*phaseWork+entry+9956) patch post v start priorRows selected owners faces room dir addr res loc ∧
      previous+res.time+replacementPotential (J) d after_.selected (rv'.selections.image PointCertificate.origin)
        after_.energy rv'.energy csp scale'≤
      replacementPotential I d whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp scale'+
        replacementConstant csp scale'*(1+L.length+res.output.length) := by
  obtain ⟨edges,images⟩ := x.images legal gp' ex' ent
  have fit := x.router stream gp' ex' h tapes images
  have borders := h.borders (edges:=edges)
  have model := x.scan_model stream gp' ex' h
  obtain ⟨ticks,readPass,attach_,cost⟩ := local_scan stream fit borders h.low h.high valid stored.1 stored.2 ok model local_
  have combined := scan_prefix bounded init cost
  obtain ⟨out,tableOut,done_,transfer,time⟩ :=
    x.return_packets stream ent rep legal gone gp gp' ex ex' packet marks bracket idx rows space before
      (fun q m => (images q m).pair) (fun q m => (images q m).hit) bill (scale+9956) (previous+ticks) combined
  refine ⟨edges,chargePass v.size ticks out,tableOut,images,⟨⟨_,_,readPass,attach_,done_.executes,rfl⟩,
    done_.renewed,done_.archive,transfer.charge _,done_.valid,done_.readable,done_.points,done_.report,done_.stable,done_.bases,
    done_.retained,?_⟩,?_⟩
  · have peak := done_.peak
    dsimp only [chargePass]
    omega
  · rw [Nat.add_assoc previous ticks] at time
    exact time

end DCH.Merger.Physical.PaperReplace
