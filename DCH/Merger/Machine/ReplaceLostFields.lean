module

public import DCH.Merger.Machine.ReplaceLostPayload
public import DCH.Merger.Machine.ReplaceMarkerArgs
public import DCH.Merger.SearchSpineCache
public import DCH.Merger.SearchSpineLedger
import Mathlib.Tactic

/-! Attach the moving and stationary edges from the callback's
actual shells and replies. No endpoint lies on a virtual ray in
the represented strip. -/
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

variable {k : Cut} {left right : Bool}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv' : Opposite (K:=K) nextTab after_.bands} {links : Links.Store}

open ReverseJobs
variable {stored : Spine.EdgeFields} {regs : Spine.LostTables}

def saveEdges (v u : Mem) (d : Bool) (requests : List Shells) (answers : List EqualityIndex.Reply)
    (links : Links.Store) (stored : Spine.EdgeFields) (tape : Tape) : TimeM ℕ (Option Spine.EdgeFields) := do
  TimeM.tick 3
  let some edges ← CrossingFields.copy v.heap d requests answers | return none
  let written ← Spine.attachEdges links u.heap stored tape edges
  return some written

local notation "data_" => fun q => CrossingFields.ofProposal d (RecordTrace.edges tr q)
local notation "index_" => fun q => OwnerPair.publicId (Prod.fst (Binding.out (RecordTrace.items tr q)))

theorem RecordTrace.Valid.edge_data (run : traced_) (entry : BridgeEntry post prior v room) :
    Spine.ContainsEdges S T inner_ data_ := by
  intro q m
  have movable := entry.scene.points d
  have fixed := entry.scene.points (!d)
  rw [fixedSide] at fixed
  have pair := run.pair _ m
  have hit := run.hit _ m
  cases d
  · exact ⟨⟨_,_,rfl,source_adjacent pair.left movable hit.1.1,hit.1.1⟩,
      ⟨_,_,rfl,source_adjacent pair.right fixed hit.1.2,hit.1.2⟩⟩
  · exact ⟨⟨_,_,rfl,source_adjacent pair.right movable hit.1.2,hit.1.2⟩,
      ⟨_,_,rfl,source_adjacent pair.left fixed hit.1.1,hit.1.1⟩⟩

theorem RecordTrace.Valid.edge_fields (run : traced_) (entry : BridgeEntry post prior v room)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (fr : FringeInput part rv view lo hi T)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (phase : PhaseStream patch arr work)
    (win : Spine.Window a.point b.point c.point e.point left right k)
    (cv : Spine.Cover after_ rv' k.after) (valid : Links.Valid links k.after)
    (initial : Spine.BothEdges S V b.point (crossingPoints whole) stored) :
    let out := saveEdges v tr.cross d inputs_ replies_ links stored k.fresh
    ∃now,out.ret=some now ∧ Spine.BothEdges S T last.point (crossingPoints after_) now ∧
      Spine.OffWindow b.point inner_ stored.moving now.moving ∧
      Spine.OffWindow b.point inner_ stored.fixed now.fixed ∧
      out.time≤32*k.fresh.length+52*(inner_).length+42 := by
  have payloads := fun q m => entry.cross_payload (run.pair q m)
  obtain ⟨copied,time⟩ := CrossingFields.copied (image:=tr.edges)
    (fun q => (tr.items q).out) d payloads
  have rows (q) (m : q∈inner_) : Column tr.cross.heap ((index_) q,q.1) := (run.resolve.data q m).column
  have full (x : EdgeEquality S T G)
      (range : patch.low.point.1<x.point.1 ∧ x.point.1<patch.high.point.1) : x.point∈inner_ := by
    rw [patch.lowColumn,patch.highColumn] at range
    exact tr.plan.toWindowGeometry.complete_face gp ex range
  obtain ⟨both,mov,fixed,cost⟩ :=
    Spine.attach_edited win phase fr bracket full cv valid initial (run.edge_data entry) rows
  simp only [saveEdges,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.ret_pure,
    TimeM.time_pure,copied,time]
  exact ⟨_,rfl,both,mov,fixed,by omega⟩

end DCH.Merger.Physical.PaperReplace
