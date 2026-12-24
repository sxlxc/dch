module

public import DCH.Merger.Machine.ReplaceDualBudget

/-! The same forward pass drives ordinary reverse refinement and the full
publication and report. The returned archive includes the exact suspended
splitters produced by the reverse loop. -/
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
local notation "scan_" valid:max stream:max image:max => scanRun route sta mov base valid part.live arr headSeed seeds (PhaseStream.raw stream) (phasePackets_ image stream) t v d

variable {book : StationStore} {ids : Array ℕ} {k : Mem}
  {nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ}
local notation "stations_" => StationLine book nameAt oldPort whole
local notation "guardsRun_" x:max y:max valid:max stream:max image:max => guardRun book ids k x y sta mov base valid part.live arr (PhaseStream.raw stream) (phasePackets_ image stream) t v d

variable {back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)}
  {leftAnchor rightAnchor : Point} {limit : ℕ}
local notation "fringe_" => FringeInput part rv post.view leftAnchor rightAnchor T
local notation "complete_" => part.Complete post.view rv arr back nextTab leftAnchor rightAnchor csp limit
local notation "packaged_" edit_:max image:max stream:max => packetStream
  (sourceRef orig_ (publicEvent owners) faces image (Prod.fst (SiteEnd.point (ArchivePatch.low edit_)))
    (Prod.fst (SiteEnd.point (ArchivePatch.high edit_))))
  (PhaseStream.margins stream) (PhaseStream.raw stream)
local notation "completeRun_" valid:max edit_:max pass_:max map_:max => guardRun book ids k leftAnchor rightAnchor
  sta mov base valid part.live arr (PhaseStream.raw pass_) (packaged_ edit_ map_ pass_) t v d

variable {aux : ReverseFingers}
local notation "reversed_" => ReverseFingers.Valid aux (post.chain (!d)) faces S V G K
/-- Identify the two optional endpoint substitutions in the scan
that supplies the callback list. All names in the interior still come
from the emitted source edges, including on the opposite input. -/
def Emission {X Y Z : Finset Point} {H : Finset Shortcut} {baseTable : CandidateTable X}
    {a b c e : SiteEnd X Y H} {hist : Sites baseTable a b} {sub : hist.Local c e}
    {f g : SiteEnd X Z H} {next : Sites baseTable f g} {len : ℕ}
    (edit : ArchivePatch sub next len) (side : Bool) (selected : Point → ℕ)
    (owners : Point → OwnerPair) (faces : Point → EndRow) (image : Point → Proposal)
    (route : Router) (src : SourceStream) :=
  ∃ (a : ColumnArray (UpperChain (discretize Z H))) (work : ℕ) (stream : PhaseStream edit a work),
    src = route.reframe (packetStream
      (sourceRef (guardOf side selected owners) (publicEvent owners) faces image
        edit.low.point.1 edit.high.point.1) stream.margins stream.raw)

local notation "dual_" valid:max built:max edit_:max image:max => fun result => dualRun
    book ids k leftAnchor rightAnchor sta mov base valid part.live arr
  K nextTab aux back (SplicePost.view post) (Opposite.blocks rv) (ReverseFingers.guard aux faces) built t v d result
    (Emission edit_ d selected owners faces image)

variable (post) in
theorem SplicePost.return_dual (ent : BridgeEntry post prior v room) (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (idx : index_) (rows : registry_) (space : reserved_) (before : prior_)
    (line : stations_) (fixed : ids=(UpperChain S).toArray.map selected)
    (hp : k.reg 60=.ptr (nameAt c)) (hq : k.reg 61=.ptr (nameAt e))
    (h : fringe_) (domains : ∀x∈Set.Icc (Prod.fst (SiteEnd.point a)) (Prod.fst (SiteEnd.point b)),
  InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) (run : complete_) (paid : entry+limit≤whole.energy+rv.energy+7*(∑z∈S,(phase S V whole.selected z).credit csp)+
  (∑z∈V,(phase V S (rv.selections.image PointCertificate.origin) z).credit csp)+phaseFee csp L.length)
    (reverseFields : reversed_) (tapes : tapes_) (valid : ∀x,base.Valid x)
    (ok : valid_) (init : SplitArray.potential arr.keys.size≤entry)
    (scale previous : ℕ) (bounded : previous≤scale*(entry+1+L.length)) :
    let scale' := dualScale scale
    ∃(u w : SiteEnd S T G) (forward : Sites table u w) (reverse : Opposite (K:=K) nextTab forward.bands)
      (count effort : ℕ) (edit : ArchivePatch part forward count) (stream : PhaseStream edit arr effort),
      stream.Second post.view rv back reverse ∧
      (edit.low.point.1<leftAnchor.1 ∧ rightAnchor.1<edit.high.point.1) ∧
      PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) edit rv reverse entry effort csp ∧
      ∃built res tableOut image,built <:+: reverse.blocks ∧
      VisitedSecond stream post.view rv back nextTab (aux.guard faces) (aux.reader v.heap d) built reverse.blocks ∧
      RepairResult image (dual_ valid built edit image) (dualScratch I d entry effort L.length) edit post v start priorRows selected owners faces room dir addr res tableOut ∧
      previous+res.time+dualPotential (J) d forward.selected (reverse.selections.image PointCertificate.origin)
        forward.energy reverse.energy csp scale'≤
      dualPotential I d whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp scale'+
        dualConstant csp scale'*(1+L.length+res.output.length) := by
  obtain ⟨u,w,forward,reverse,count,effort,edit,stream,second,charge,gap,contains,image,out,tableOut,images,done_,bill⟩ :=
    post.from_complete ent rep legal gone gp gp' ex ex' packet marks idx rows space before line fixed hp hq h
      domains run paid tapes valid ok init scale previous bounded 466
  let encode : SiteEnd S T G → PhaseRef :=
    sourceRef orig_ (publicEvent owners) faces image edit.low.point.1 edit.high.point.1
  have supply (g : EdgeEquality S T G) :
      (aux.reader v.heap d).Supplies (UpperChain (discretize S K)) (encode (.equality g)) g.point := by
    by_cases inner : edit.low.point.1<g.point.1 ∧ g.point.1<edit.high.point.1
    · have img := images _ (contains g inner.1 inner.2)
      exact reverseFields.read_inside h.rev h.shrink g img (ent.cross_payload img.pair) inner.1 inner.2
    exact reverseFields.read_outside h.edit h.left h.right gap g inner
  obtain ⟨built,cost,core,sub,visits,time⟩ := second_call (encode:=encode) (fetch:=aux.reader v.heap d)
    stream second h reverseFields.guards supply
  rw [post.fresh] at time
  refine ⟨u,w,forward,reverse,count,effort,edit,stream,second,gap,charge,built,chargePass v.size cost out,tableOut,image,sub,visits,
    done_.prepend ?_ ?_,?_⟩
  · intro call
    exact dual_run book ids k leftAnchor rightAnchor sta mov base valid part.live arr K nextTab aux back post.view rv.blocks (aux.guard faces) built t v d call core
      (Emission edit d selected owners faces image) (fun _ => ⟨arr,effort,stream,rfl⟩)
  · unfold dualScratch
    omega
  · exact dual_settle bill time

end DCH.Merger.Physical.PaperReplace
