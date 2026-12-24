module

public import DCH.Merger.Machine.ReplaceRecordTrace
public import DCH.Merger.Machine.ReplaceEntrySpace

/-! The other input's lost equalities survive the crossing resolver, draft queue, publication and bridge repair. -/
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

variable {tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch} {h : Storage}
local notation "traced_" => RecordTrace.Valid tr post v start priorRows selected owners faces room dir addr h
local notation "trOwners" => publishedPairs I owners (RecordTrace.items tr)
local notation "trFaces" => WindowPlan.nextFaces (RecordTrace.plan tr)
local notation "trPublic" => publicEvent trOwners
local notation "trGuards" => guardOf d selected trOwners
local notation "newFoot" es' => footprint root l r (post.chain false) (post.chain true) es'
local notation "newSrc" => fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true)
local notation "newTag" => fun e : EdgeEquality S T G => trFaces (EdgeEquality.point e)
local notation "newLog" => logOf newTag after_

theorem RecordTrace.Valid.opposite (run : traced_) {q} (m : q∈(J).points) (g : Bool) {w}
    (rd : read v.heap (room q true) (field (!d) g)=some w) :
    read h (room q true) (field (!d) g)=some w := by
  obtain ⟨z,x,job,archive⟩ := run.result.trace
  obtain ⟨es',dest,now,next,bridge,_,_,_,_,k,lost,born,pass,frame⟩ := archive.addresses
  have uncut : room q true∉x.dead := by
    intro hit
    obtain ⟨row,inside,eq⟩ := List.mem_map.mp hit
    have member : row∈priorRows := by rw [job.parts];simp [inside]
    exact (run.layout.prior row member).2.1 q true eq.symm
  have target : room q true∈x.P := (archive.layout.domain q m).2 ▸ x.private_ q
  have fed : read tr.fed.heap (room q true) (field (!d) g)=some w :=
    (run.feed.2.1 _ _ (.inl (fun hit => (run.layout.guards hit).1.2.1 q true rfl))).trans
      (allocated_read run.resolve.alloc rd)
  exact (frame.slots q m _ (by cases d <;> cases g <;> decide)).trans
    ((pass.writes.opposite _ target g).trans ((drop_read z.heap _ uncut).trans
      (allocated_read job.allocation fed)))

theorem RecordTrace.Valid.marked (run : traced_) :
    ∃rows,MarkedSites h trFaces trPublic trGuards after_ start rows tr.plan.P (J).points
      post.loc (fun q => room q true) d := by
  obtain ⟨z,x,job,archive⟩ := run.result.trace
  refine ⟨x.retained,?_⟩
  rw [←run.public_,←run.ids,←run.base,←job.parent]
  exact archive.site

def keptSlots (d : Bool) (next : Log) (slots : Bool→Point→Bool→Option ℕ) :=
  fun g => if g=d then cacheSlot next else slots g

theorem RecordTrace.Valid.cache (run : traced_) (ent : BridgeEntry post prior v room)
    (before : EqualityFields was prior slots (fun g => cells g A B)) :
    EqualityFields h room (keptSlots d newLog slots) newSrc := by
  obtain ⟨z,x,job,archive⟩ := run.result.trace
  obtain ⟨es',dest,now,next,bridge,_⟩ := archive.addresses
  obtain ⟨rows,next_⟩ := run.marked
  intro g c m j
  have inside : c.point∈(J).points :=
    bridge.coordinates.mp (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=g) m))
  by_cases same : g=d
  · subst g
    rw [keptSlots,ite_eq_left rfl]
    exact next_.resident.incidence.read inside j
  · have fixed : c∈cells g A B := by
      have eq : cells g (post.chain false) (post.chain true)=post.chain g := by cases g <;> rfl
      change c∈cells g (post.chain false) (post.chain true) at m
      rw [eq] at m
      simpa only [SplicePost.chain,patched,same,↓reduceIte] using m
    have point := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=g) fixed)
    rw [keptSlots,ite_eq_right same]
    have inv : g=(!d) := by cases d <;> cases g <;> first | rfl | contradiction
    subst g
    exact run.opposite inside j (ent.readRoom _ point true _ (by cases d <;> cases j <;> decide)
      _ (before _ _ fixed j))

end DCH.Merger.Physical.PaperReplace
