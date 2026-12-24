module

public import DCH.Merger.Machine.ReplacePacketRun

/-! Physical publication from phase packets to the caller. The
ordered report, old locator preservation, bridge image and retained
heap equation all refer to the result of the same execution. -/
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

def batchFor (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) : EqualityIndex.Batch :=
  ⟨plan.owner (ownerKey patch.low),plan.owner (ownerKey patch.high),
    (drafts plan.nextFaces patch.window.live).map (Draft.args plan.owner plan.pub)⟩

def packetHeap (n m z innerCount births out : ℕ) :=
  max (packetCost n z) (innerCount+3*births+max (12*n+32*z+52) (z+max (m+z) (4+out)))

structure PacketReturn (src : SourceStream) (patch : ArchivePatch part after_ n)
    (post : SplicePost was t I d p L root l r A B es xs slots) (v : Mem) (priorRows : List SiteRow)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (res : CallResult (StreamState d))
    (loc : LocatorTable) : Prop where
  executes : packetRun src t v d res
  renewed : post.Renewed res.state.heap room dir addr
  archive : ∃(plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) (w : Mem),
    w.size=v.size+(EqualityIndex.interior patch.window.live).length+3*bornLen ∧
    GuardReturn plan w priorRows post room dir addr res.state.heap
  valid : loc.Valid (J)
  readable : ∀q∈(J).visible,(wideInterface (afterFeed d)).read res.state (loc.locate q)=some q
  points : ∀q∈(J).points,loc.locate q=post.loc q
  report : res.output=(I.report (J)).map loc.locate
  stable : ∀q∈I.visible,q∈(J).visible → loc.locate q=locate es q
  bases : (basesOf A B).update (basesOf (post.chain false) (post.chain true)) I d p (xs.map fun c => (c.point,c.base))
  retained : res.state.heap.keys.card+I.eventSet.card+5+(bankIds post.bank).length+
    bornLen+patch.old.localPart.live.records.length=
      v.size+(EqualityIndex.interior patch.window.live).length+3*bornLen+patch.window.live.records.length+(J).eventSet.card
  peak : res.peak≤v.size+packetHeap n patch.old.localPart.live.records.length patch.window.live.records.length
    (EqualityIndex.interior patch.window.live).length bornLen res.output.length

variable {stream : PhaseStream patch arr phaseWork} {res : CallResult (StreamState d)}
  {tableOut : LocatorTable} {input : SourceStream} {ticks : ℕ}

/-- The charged tail beginning with the exact crossing heap and
writer arguments. The same state and output pass through outer calls. -/
def Sent (batch : EqualityIndex.Batch) (s : Mem) (d : Bool)
    (res : CallResult (StreamState d)) :=
  ∃finish,writeBatch batch s d finish ∧ finish.state=res.state ∧ finish.output=res.output ∧
    finish.time≤res.time ∧ finish.peak≤res.peak

theorem StreamReturn.attach_packets
    (out : StreamReturn stream plan result_ priorRows post room dir addr res tableOut)
    (start : SourceStream.Resolve input d v u (batchFor plan) ticks)
    (work : ticks≤packetCost n z_) (sz : u.size=v.size+innerLen+3*bornLen)
    (peak : res.peak≤u.size+max (12*n+32*z_+52) (z_+max (m_+z_) (4+res.output.length))) :
    ∃ans,PacketReturn input patch post v priorRows room dir addr ans tableOut ∧
      ans.output=res.output ∧ ans.time≤ticks+res.time ∧ ans.state=res.state ∧
      Sent (batchFor plan) result_ d ans := by
  obtain ⟨last,go,state,output,cost,bound⟩ := write_after_decode out.executes
    (decode_ports plan.owner plan.pub plan.nextFaces stream).1
  let ans : CallResult (StreamState d) :=
    ⟨last.state,last.output,ticks+last.time,max (v.size+ticks) last.peak⟩
  have eq : ans.state=res.state := state
  refine ⟨ans,⟨⟨u,batchFor plan,ticks,last,start,go,rfl⟩,eq.symm ▸ out.renewed,?_,out.valid,?_,
    out.points,output.trans out.report,out.stable,out.bases,?_,?_⟩,output,Nat.add_le_add_left cost ticks,eq,
    last,go,rfl,rfl,Nat.le_add_left _ _,le_max_right _ _⟩
  · obtain ⟨w,size,_,hold⟩ := out.archive
    exact ⟨plan,w,size.trans sz,eq.symm ▸ hold⟩
  · rw [eq];exact out.readable
  · rw [eq,←sz]
    exact out.retained
  · change max (v.size+ticks) last.peak≤v.size+packetHeap _ _ _ _ _ last.output.length
    rw [output]
    unfold packetHeap
    refine max_le (Nat.add_le_add_left (work.trans (le_max_left _ _)) _) (bound.trans (peak.trans ?_))
    rw [sz,Nat.add_assoc v.size, Nat.add_assoc v.size]
    exact Nat.add_le_add_left (le_max_right _ _) _

end DCH.Merger.Physical.PaperReplace
