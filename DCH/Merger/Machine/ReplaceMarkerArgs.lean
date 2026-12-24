module

public import DCH.Merger.Machine.ReplaceMarkerMargins
import Mathlib.Tactic

/-! Build writer arguments directly from the saved ports and
the replies from the spine. This walk never searches for old crossings. -/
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


open ReversePatch
open Cslib.Algorithms.Lean

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {g : Links.Store} {ids : Spine.Markers}
  {view : SpliceView} {lo hi : Point}
local notation "inner_" => EqualityIndex.interior patch.window.live
local notation "replies_" => List.map (fun q => Binding.out (RecordTrace.items tr q)) inner_
local notation "inputs_" => List.map (fun q => shells (RecordTrace.edges tr q)) inner_

variable {route outer : Router} {src : SourceStream} {image : Point → Proposal}
  {res : CallResult (StreamState d)}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {work : ℕ}
local notation "guard_" => guardOf d selected owners
local notation "faces_" => endPort guard_ (publicEvent owners) faces
local notation "ref_" edges_:max => sourceRef guard_ (publicEvent owners) faces edges_
  (Prod.fst (SiteEnd.point (ArchivePatch.low patch))) (Prod.fst (SiteEnd.point (ArchivePatch.high patch)))
local notation "original" edges_:max st:max => packetStream (ref_ edges_) (PhaseStream.margins st) (PhaseStream.raw st)

def directBatch (src : SourceStream) (side : Bool) (answers : List EqualityIndex.Reply) :
    TimeM ℕ (Option EqualityIndex.Batch) := do
  let req ← src.gather
  TimeM.tick 3
  let some q := req | return none
  let args ← EqualityIndex.attach side q.low q.list answers
  pure (args.map fun jobs => ⟨q.low.guard,q.high.guard,jobs⟩)

theorem RecordTrace.Valid.arguments (run : traced_) (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (ex : exclusive I)
    (stream : PhaseStream patch arr work) :
    let out := directBatch (original tr.edges stream) d replies_
    out.ret=some (batchFor tr.plan) ∧ out.time≤12*n+36*patch.window.live.records.length+58 := by
  let x := tr.plan.toWindowGeometry
  have zip_ := x.attach_run (faces:=faces) (selected:=selected) ok legal gp ex run.bracket run.resolve stream
  obtain ⟨gather,bound⟩ := gather_packets guard_ (publicEvent owners) faces tr.edges stream
  have left := x.reuse_port (faces:=faces) (selected:=selected) (owners:=owners) (items:=tr.items)
    ok legal gp ex run.bracket List.mem_cons_self (by simp)
  have right := x.reuse_port (faces:=faces) (selected:=selected) (owners:=owners) (items:=tr.items)
    ok legal gp ex run.bracket patch.window.live.last_record (by simp)
  simp only [directBatch,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.time_pure,
    TimeM.ret_pure,gather,zip_.1,zip_.2,Option.map_some]
  constructor
  · rw [batchFor,run.ids,run.public_,run.fresh]
    congr 2
    · exact (congrArg EndPort.guard left).symm
    · exact (congrArg EndPort.guard right).symm
  · omega

end DCH.Merger.Physical.PaperReplace
