module

public import DCH.Merger.Machine.ReplaceDirectStart
public import DCH.Merger.Machine.ScanSavedStream
public import DCH.Merger.SearchSpineLead
import Mathlib.Tactic

/-! Read and run the forward problem from the shared endpoints. The expanded exterior router is a proof of the local router's correctness and requires no traversal. -/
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


open Reestablish
variable {fields : Spine.Leads} {marks : List MarkedVertex} {labels : List EdgeNames}
  {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize ((I.replace d p L).side d).toFinset G)) EdgeLabels}
  {basis : ColumnArray (UpperChain (I.side (!d)).toFinset)}
  {valid : ∀x,basis.Valid x} {origins : Array ℕ}
local notation "ports_" => endPort (guardOf d selected owners) (publicEvent owners) faces
local notation "valid_" => GuardedArray arr (Prod.fst (SiteEnd.point c)) (Prod.fst (SiteEnd.point e))
local notation "start_" => Spine.address b.point c
local notation "stop_" => Spine.address b.point e
local notation "load_" => Spine.Leads.load fields g d origins start_ stop_ lo hi
local notation "geo_" => WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch

variable {input : StationInput}

theorem WindowGeometry.route_at (x : geo_)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (left : x.left=lo) (right : x.right=hi)
    (reached : patch.old.Reached lo hi)
    (gap : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (fixed : origins=(UpperChain S).toArray.map selected)
    (close : input.route=Router.around d origins ports_ c e lo hi) :
    ∃outer,SavedRoute (I:=I) (d:=d) (p:=p) (L:=L) outer patch selected owners faces ∧
      Router.Narrows S T G outer input.route c.point.1 e.point.1 := by
  obtain ⟨first_,last_⟩ := x.anchor_columns gp ex
  rw [left] at first_
  rw [right] at last_
  rw [patch.lowColumn,patch.highColumn] at gap
  refine ⟨_,?_,close.symm ▸ near_route d origins (ports_) patch.old reached gap first_ last_⟩
  exact ⟨rfl,fixed,patch.lowColumn.symm,patch.highColumn.symm,rfl,rfl⟩

theorem WindowGeometry.forward_scan (x : geo_) (stream : PhaseStream patch arr work)
    (saved : PassTape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots)
    (entry : BridgeEntry post prior v room) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (left : x.left=lo) (right : x.right=hi)
    (fr : FringeInput part rv view lo hi T) (shown : view.old∈upperVertices (S∪V : Finset Point))
    (reached : patch.old.Reached lo hi)
    (gap : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (live : Spine.Resident g whole rv) (lookup : fields.Valid whole ports_)
    (fixed : origins=(UpperChain S).toArray.map selected)
    (tapes : SourceTapes post.chain d sta mov) (valid : ∀x,basis.Valid x)
    (ok : valid_) :
    ∃input image src cost, (load_).ret=some input ∧ (load_).time≤452 ∧
      readStreamTape input.route sta mov basis valid part.live arr input.head input.seeds stream.raw
        src cost patch.window.live.slots ∧
      Emission patch d selected owners faces image input.route src ∧
      (∀q∈inner_,CrossingImage post.chain (image q) q) ∧
      src=input.route.reframe (original image stream) ∧
      cost≤60*work+SplitArray.potential arr.keys.size+9956 := by
  obtain ⟨⟨arg,found,first_,rest,close⟩,fee⟩ := lookup.read live fr shown d origins
  obtain ⟨outer,h,narrow⟩ := x.route_at gp ex left right reached gap fixed close
  obtain ⟨edges,images⟩ := x.images legal gp ex entry
  have fit := x.router stream gp ex h tapes images
  have model := x.scan_model stream gp ex h
  obtain ⟨ticks,pass,_,cost⟩ := local_scan_tape stream saved fit (h.borders (edges:=edges)) h.low h.high valid
    first_ rest ok model narrow
  exact ⟨arg,edges,_,ticks,found,fee,pass,⟨arr,work,stream,rfl⟩,images,rfl,cost⟩

end DCH.Merger.Physical.PaperReplace
