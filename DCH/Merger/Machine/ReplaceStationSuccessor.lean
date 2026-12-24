module

public import DCH.Merger.Machine.ReplaceStationImage

/-! Run station renewal on the recovered records and reuse the ordered keys through both shortcut changes. -/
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

theorem RepairTrace.BothConnected.stations
    (link : r.BothConnected edge tags store fixed sweep a updated) :
    Stations.keys a.forward=Stations.keys r.slice.forward ∧ r.Recovered a.owners a.faces := by
  obtain ⟨prev,old,now,_,rfl⟩ := link.2.2.1
  obtain ⟨_,_,_,_,rows,_,_,_,_,first,replies,_⟩ := old
  refine ⟨?_,replies⟩
  simp only [IndexedArchive.withBack,Stations.keys,List.map_cons,record_owner_keys,rows,first]

def RepairTrace.StationWrites (r : RepairTrace x) (idx : Seeds) (a : IndexedArchive u.table x.next N)
    (call : TimeM ℕ StationStore) :=
  ∃(array : ColumnArray (UpperChain (discretize T u.G))) (stream : PhaseStream r.slice.edit array r.effort)
      (tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) r.slice.edit),
    stream.Second x.post.view u.rev (x.post.valid.packetArray x.back) r.slice.reverse ∧
    VisitedSecond stream x.post.view u.rev (x.post.valid.packetArray x.back) x.next (u.aux.guard u.faces)
      (u.aux.reader x.v.heap d) r.built r.slice.reverse.blocks ∧
    tr.Valid x.post x.v u.start u.rows u.selected u.owners u.faces x.room s.dir s.addr r.res.state.heap ∧
    a.owners=publishedPairs I u.owners tr.items ∧ a.faces=tr.plan.nextFaces ∧
    call=Stations.renew idx x.v.heap u.book d
      (packetStream (sourceRef (guardOf d u.selected u.owners) (publicEvent u.owners) u.faces tr.edges
        r.slice.edit.low.point.1 r.slice.edit.high.point.1) stream.margins stream.raw)
      ((EqualityIndex.interior r.slice.edit.window.live).map fun q => (tr.items q).out)

variable {fresh : SourceFace.Slots}

theorem RepairTrace.ForwardStep.renew_stations (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (link : r.BothConnected edge tags store fixed sweep a updated)
    (old : (u.archive edge).Stationed (d:=d) store s u.start u.selected initial fixed ports u.sta idx u.book)
    (next : a.Ported (d:=d) updated img u.start u.selected newTags newFixed fresh u.sta)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (gp' : GeneralPosition (J).points) (ex' : exclusive (J)) :
    ∃call,r.StationWrites idx a call ∧
      a.Stationed (d:=d) updated img u.start u.selected newTags newFixed fresh u.sta idx call.ret ∧
      call.time≤12*r.effort+192*r.slice.edit.window.live.records.length+2112 := by
  have house := old.ported.tapes.base.main.housed
  obtain ⟨_,rep⟩ := house.links.ready
  have events : Recorded I u.whole := recorded rep.legal gp ex house.cuts house.inner
  obtain ⟨eq,tr,run,_,owners,faces⟩ := link.stations
  have nd := names_unique next.tapes.base.main.housed gp' ex'
  rw [eq,owners,faces] at nd
  obtain ⟨entry⟩ := step.checked.start.entry
  obtain ⟨array,stream,second,visited⟩ := step.checked.second
  have same : x.post.chain (!d)=cells (!d) s.A s.B := by cases d <;> rfl
  have index := old.seeds
  rw [←same] at index
  obtain ⟨line,paid⟩ := run.station_run stream entry events old.line index nd rep.legal legal gp ex
  refine ⟨_,⟨array,stream,tr,second,visited,run,owners,faces,rfl⟩,⟨next,?_,?_⟩,?_⟩
  · rw [step.cells_after]
    exact index
  · dsimp only
    rw [station_iff,eq,owners,faces]
    exact (station_iff _).mp line
  · have short := stream.paid
    rw [stream.length] at short
    omega

end DCH.Merger.Physical.PaperReplace
