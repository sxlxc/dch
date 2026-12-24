module

public import DCH.Merger.Machine.ReplaceResolvePackets

/-! The executable suffix starts with the writer arguments produced
by the crossing driver. The simulated address-stream decoding is removed
from both time and peak, leaving a single charged decode in the call. -/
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

def writeBatch (batch : EqualityIndex.Batch) (s : Mem) (d : Bool) (res : CallResult (StreamState d)) :=
  ∃u ticks tail_,Feed batch.jobs (prime s batch.low batch.high) u ticks ∧
    (wideInterface (afterFeed d)).evaluates ((afterFeed d).state (afterFeed d).first (wideStart u)) tail_ ∧
    res=⟨tail_.state,tail_.output,4+ticks+tail_.time,max (s.size+4+ticks) tail_.peak⟩

def packetRun (src : SourceStream) (t v : Mem) (d : Bool) (res : CallResult (StreamState d)) :=
  ∃u batch ticks finish,src.Resolve d v u batch ticks ∧ writeBatch batch (crossReturn t u) d finish ∧
    res=⟨finish.state,finish.output,ticks+finish.time,max (v.size+ticks) finish.peak⟩

theorem write_after_decode {input : PortStream} {batch : EqualityIndex.Batch} {res : CallResult (StreamState d)}
    (exec : PortStream.eval input s d res) (decode : (PortStream.decode input).ret=some batch) :
    ∃finish,writeBatch batch s d finish ∧ finish.state=res.state ∧ finish.output=res.output ∧
      finish.time≤res.time ∧ finish.peak≤res.peak := by
  obtain ⟨w,_,tail_,⟨b,ticks,id,feed,rfl⟩,go,rfl⟩ := exec
  obtain rfl := Option.some.inj (id.symm.trans decode)
  refine ⟨⟨tail_.state,tail_.output,4+ticks+tail_.time,max (s.size+4+ticks) tail_.peak⟩,
    ⟨w,ticks,tail_,feed,go,rfl⟩,rfl,rfl,?_,?_⟩
  · dsimp;omega
  · dsimp;omega

theorem write_inputs
    (stream : PhaseStream patch arr phaseWork)
    {res : CallResult (StreamState d)}
    (out : PortStream.eval (portStream guards_ pub_ updates_ stream.margins stream.raw) s d res) :
    ∃finish,writeBatch batchOut_ s d finish ∧ finish.state=res.state ∧ finish.output=res.output ∧
      finish.time≤res.time ∧ finish.peak≤res.peak := by
  exact write_after_decode out (decode_ports guards_ pub_ updates_ stream).1

def callbackScale (scale : ℕ) := scale+(stepLimit+1)+probeCost+2075

theorem prepaid_packets {scale previous n m z size w ticks entry : ℕ}
    (bound : previous≤scale*prefixVolume entry w m z n) (len : size≤w+168)
    (paid : ticks≤packetCost size z) :
    previous+ticks≤callbackScale scale*prefixVolume entry w m z n := by
  have volume : z≤prefixVolume entry w m z n := by unfold prefixVolume;omega
  have fixed : 1≤prefixVolume entry w m z n := by unfold prefixVolume;omega
  have act := Nat.mul_le_mul_left (stepLimit+1) volume
  have bank := Nat.mul_le_mul_left probeCost fixed
  rw [Nat.mul_one] at bank
  unfold callbackScale
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  unfold packetCost batchCost at paid
  unfold prefixVolume at *
  omega

end DCH.Merger.Physical.PaperReplace
