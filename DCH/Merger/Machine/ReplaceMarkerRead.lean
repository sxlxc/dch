module

public import DCH.Merger.Machine.ReplaceMarkerBatch
public import DCH.Merger.Machine.ReplaceDualCall
public import DCH.Merger.Machine.ScanRequests
import Mathlib.Tactic

/-! The same proposals drive phase I, the bounded marker search,
native births and the actual writer. The old marked-interval probe is
no longer required to execute the callbacks. -/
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

variable {route : Router} {src : SourceStream} {image : Point → Proposal}
  {res : CallResult (StreamState d)}

def ReadCrossings (g : Links.Store) (ids : Spine.Markers) (l r : Links.Ref)
    (src : SourceStream) (side : Bool) (s u : Mem) (answers : List EqualityIndex.Reply) (time : ℕ) :=
  let requests := src.direct
  ∃cost, ReadBatch side (markerReader g ids l r) s requests.ret u answers cost ∧
    time=requests.time+cost+3

theorem RecordTrace.Valid.read_crossings (run : traced_) (ok : I.Legal)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points)
    (gp' : GeneralPosition (J).points) (ex : exclusive I) (ex' : exclusive (J))
    (fr : FringeInput part rv view lo hi T) (shown : view.old∈upperVertices (S∪V : Finset Point))
    (held : Spine.Resident g whole rv) (seen : Spine.Labelled whole ids (publicEvent owners))
    (emitted : Emission patch d selected owners faces image route src)
    (wrote : tr.Wrote image t res) :
    ∃ticks,ReadCrossings g ids (Spine.address b.point c) (Spine.address b.point e)
      src d v tr.cross replies_ ticks ∧
      ticks≤12*n+batchCost (inner_).length+24 ∧
      Sent (batchFor tr.plan) (crossReturn t tr.cross) d res := by
  obtain ⟨rfl,posted⟩ := wrote
  obtain ⟨array,charge,phase,rfl⟩ := emitted
  obtain ⟨jobs,cost⟩ := direct_requests (guardOf d selected owners) (publicEvent owners) faces tr.edges phase route
  obtain ⟨ticks,order,paid⟩ := run.markers ok legal gp gp' ex ex' fr shown held seen
  rw [←jobs] at order
  refine ⟨_,⟨ticks,order,rfl⟩,?_,posted⟩
  omega

end DCH.Merger.Physical.PaperReplace
