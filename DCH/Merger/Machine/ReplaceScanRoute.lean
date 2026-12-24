module

public import DCH.Merger.Machine.ReplaceCrossCall
public import DCH.Merger.Machine.ScanRouteProof
public import DCH.Merger.Machine.ScanStreamCall

/-! The window supplies both old guard handles. The stable table of
stationary slots is reused across the call. All geometric proposals in
the correctness proof are identified by the reads of this pass. -/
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

structure SavedRoute (route : Router) (patch : ArchivePatch part after_ n)
    (selected : Point→ℕ) (owners : Point→OwnerPair) (faces : Point→EndRow) : Prop where
  direction : route.side=d
  fixed : route.slots=(UpperChain S).toArray.map selected
  low : route.lo=patch.low.point.1
  high : route.hi=patch.high.point.1
  left : route.left=endPort (guardOf d selected owners) (publicEvent owners) faces patch.old.low
  right : route.right=endPort (guardOf d selected owners) (publicEvent owners) faces patch.old.high

local notation "savedRoute_" => SavedRoute (I:=I) (d:=d) (p:=p) (L:=L) route patch selected owners faces

theorem SavedRoute.borders (h : savedRoute_) :
    route.Borders (fetch_ : SiteEnd S T G → PhaseRef) := by
  constructor
  · intro g eq
    have same : SiteEnd.equality g=patch.low := SiteEnd.column_injective (eq.trans h.low)
    rw [same,source_saved _ _ _ _ _ _ (fun a => a.1.false),h.left,same_port _ _ _ patch.lowOwner]
  · intro g eq
    have same : SiteEnd.equality g=patch.high := SiteEnd.column_injective (eq.trans h.high)
    rw [same,source_saved _ _ _ _ _ _ (fun a => a.2.false),h.right,same_port _ _ _ patch.highOwner]

theorem WindowGeometry.scan_model (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) (h : savedRoute_) :
    RoofSite S T (discretize T G) G route.lo route.hi := by
  have bounds (K : Inputs) (geo : GeneralPosition K.points) (dis : exclusive K) :
      GeneralPosition ((K.side (!d)).toFinset∪(K.side d).toFinset : Finset Point) ∧
      Disjoint (K.side (!d)).toFinset (K.side d).toFinset := by
    cases d
    · exact ⟨by simpa only [Inputs.points,Inputs.side,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Finset.union_comm] using geo,dis.symm⟩
    · exact ⟨geo,dis⟩
  obtain ⟨geom,sep⟩ := bounds J gp ex
  rw [fixedSide] at geom sep
  rw [h.low,h.high]
  exact model_between geom sep x.cuts (endpoint_inner patch.low) (endpoint_inner patch.high)
    (x.region ⟨le_rfl,stream.span.le⟩).2 (x.region ⟨stream.span.le,le_rfl⟩).2

theorem WindowGeometry.images (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) (ent : BridgeEntry post prior v room) :
    ∃edges : Point→Proposal,∀q∈inner_,CrossingImage post.chain (edges q) q := by
  have supplied (q : Point) : ∃v : Proposal,q∈inner_ → CrossingImage post.chain v q := by
    by_cases m : q∈inner_
    · obtain ⟨v,valid⟩ := crossing_image legal.result gp ex ent.scene.points
        (x.emitted legal gp ex (interior_right m))
      exact ⟨v,fun _ => valid⟩
    · let dummy : Cell := ⟨0,0,q⟩
      exact ⟨⟨0,dummy,dummy,dummy,dummy⟩,fun z => (m z).elim⟩
  exact ⟨fun q => (supplied q).choose,fun q => (supplied q).choose_spec⟩

theorem WindowGeometry.router (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (h : savedRoute_) (tapes : tapes_) (images : ∀q∈inner_,CrossingImage post.chain (edges q) q) :
    route.Fits sta mov fetch_ := by
  have width := h.low.trans_lt (stream.span.trans_eq h.high.symm)
  refine router_fits (edges:=edges) route (by rw [h.direction];exact tapes) width
    selected h.fixed (fun _ => rfl) (h.borders (edges:=edges)) ?_
  intro g l r
  rw [h.low] at l
  rw [h.high] at r
  refine ⟨images _ (x.complete_face gp ex ?_),source_inside _ _ _ _ g l r⟩
  rw [←patch.lowColumn,←patch.highColumn]
  exact ⟨l,r⟩

end DCH.Merger.Physical.PaperReplace
