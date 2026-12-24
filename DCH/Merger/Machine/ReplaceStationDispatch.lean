module

public import DCH.Merger.Machine.ReplaceStationPorts

/-! Run the splice on the source packet stream and the actual batch of crossing replies. The statement includes the cost of gathering the source references. -/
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


variable {start : ℕ} {priorRows : List SiteRow} {selected : Point→ℕ} {owners : Point→OwnerPair} {faces : Point→EndRow}
variable {tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch} {h : Storage}
local notation "traced_" => RecordTrace.Valid tr post v start priorRows selected owners faces room dir addr h
local notation "trOwners" => publishedPairs I owners (RecordTrace.items tr)
local notation "trFaces" => WindowPlan.nextFaces (RecordTrace.plan tr)
local notation "trPublic" => publicEvent trOwners
local notation "trGuards" => guardOf d selected trOwners

open Stations Cslib.Algorithms.Lean
variable {book : StationStore} {idx : Seeds}
local notation "oldN" => Stations.directory d selected owners faces
local notation "nextN" => Stations.directory d selected trOwners trFaces
local notation "a₀" => Prod.fst patch.low.point
local notation "a₁" => Prod.fst patch.high.point
local notation "orig_" => guardOf d selected owners
local notation "fetch_" => sourceRef orig_ (publicEvent owners) faces (RecordTrace.edges tr) a₀ a₁
local notation "answers_" => requestAt a₀ a₁ (fun q => Binding.out (RecordTrace.items tr q))
local notation "inner_" => EqualityIndex.interior patch.window.live
local notation "oldLine" => StationLine book (Names.atSite oldN) (Names.port oldN) whole
local notation "newLine" store:max => StationLine store (Names.atSite nextN) (Names.port nextN) after_
local notation "lo_" => Prod.fst patch.old.low.point
local notation "hi_" => Prod.fst patch.old.high.point

variable {array : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {work : ℕ}
local notation "replies_" => List.map (fun q => Binding.out (RecordTrace.items tr q)) inner_
local notation "source_" st:max => packetStream fetch_ (PhaseStream.margins st) (PhaseStream.raw st)

theorem RecordTrace.Valid.station_run (run : traced_) (stream : PhaseStream patch array work)
    (entry : BridgeEntry post prior v room) (events : Recorded I whole) (saved : oldLine)
    (index : idx.Valid (post.chain (!d)) S selected)
    (nd : ((Stations.keys after_).map (Names.id nextN)).Nodup)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I) :
    let call := Stations.renew idx v.heap book d (source_ stream) replies_
    newLine call.ret ∧ call.time≤12*n+192*patch.window.live.records.length+96 := by
  obtain ⟨low,ready⟩ := run.ports ok legal gp ex
  obtain ⟨stamped,time⟩ := install_correct patch saved (run.wings events) nd low
    (run.seeds entry saved index) ready
  have tickets : patch.window.live.records.filterMap answers_=replies_ :=
    requested _ patch.window.live stream.span
  have same := tr.plan.toWindowGeometry.reuse_port
    (owners:=owners) (items:=tr.items) (selected:=selected) (faces:=faces) ok legal gp ex run.bracket
    List.mem_cons_self (by simp)
  have left : Names.port nextN patch.low=endPort orig_ (publicEvent owners) faces patch.low := by
    rw [run.fresh]
    exact same
  obtain ⟨input,cost⟩ := gather_packets orig_ (publicEvent owners) faces tr.edges stream
  rw [tickets,left] at stamped time
  simp only [Stations.renew,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,input]
  exact ⟨stamped,by omega⟩

end DCH.Merger.Physical.PaperReplace
