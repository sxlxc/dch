module

public import DCH.Merger.Machine.ReplaceDeltaMarkers
public import DCH.Merger.Machine.ReplaceDeltaCache
import Mathlib.Tactic

/-! Publish the phase stream, update the shared fingers and run bridge maintenance. The same callback answers feed the markers, both edge caches and both public queues. -/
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


local notation "prev_" => Sites.Local.live (Expanded.localPart (ArchivePatch.old patch))
local notation "removed_" => EqualityIndex.interior prev_

variable {u : Mem} {items : Point→ℕ} {fee : ℕ}
local notation "pick_" => markerReader g ids (Spine.address b.point c) (Spine.address b.point e)
local notation "batch_" => Difference.Batch pick_ d v inner_ image (originalId I addr) u items fee
local notation "geo_" => WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch
local notation "pub_" => publicAfter I addr items
local notation "change_" => finiteTags (J) \ finiteTags I

local notation "idOf" => Difference.names pub_
local notation "goneRows" => Difference.records idOf (Difference.changedPoints removed_ inner_)
local notation "bornRows" => Difference.records idOf (Difference.changedPoints inner_ removed_)

local notation "heads_" => Difference.prepare g ids (Spine.address b.point c) (Spine.address b.point e)
  (inward view false c.point) (inward view true e.point) (crossReturn t u) (List.map items inner_)

variable {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv' : Opposite (K:=K) nextTab after_.bands} {csp volume saved : ℕ}
local notation "selOld" => Sites.selected whole ∪ Finset.image PointCertificate.origin (Opposite.selections rv)
local notation "selNew" => Sites.selected after_ ∪ Finset.image PointCertificate.origin (Opposite.selections rv')

local notation "nextSrc" => fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true)
variable {result : CallResult (Difference.State d)} {loc : LocatorTable}
  {es' : List Item} {dest : Tagged→ℕ} {now : Ray→Option RayRow} {newAtlas : Atlas (I.replace d p L) (fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true))}

local notation "returned_" => Difference.Returned post v patch rv rv' g ids view image room dir addr
  u items fee csp result loc es' dest now newAtlas

open ReverseJobs
variable {k : Cut} {links : Links.Store} {cache : Spine.Cache} {zs : Tape}
local notation "win_" => Spine.Window a.point b.point c.point e.point (inward view false c.point) (inward view true e.point) k
local notation "data_" => fun q => CrossingFields.ofProposal d (image q)
local notation "rows_" => Spine.dataRows items data_ inner_

def Difference.Dispatch (g links : Links.Store) (ids : Spine.Markers) (cache : Spine.Cache)
    (l r : Links.Ref) (left right : Bool) (src : SourceStream) (d : Bool)
    (t v : Mem) (spent fresh front back : Tape)
    (tags : Spine.Markers) (updated : Spine.Cache) (result : CallResult (Difference.State d)) (ticks : ℕ) :=
  let requests := src.direct
  ∃u answers names fee, Collect (markerReader g ids l r) d v requests.ret u answers names fee ∧
    let restore := refresh g links cache u.heap d answers spent fresh front back
    let mark := Spine.register links u.heap ids fresh names
    let queues := prepare g ids l r left right (crossReturn t u) names
    tags=mark.ret ∧ updated=restore.ret ∧
    (wideInterface (program d)).evaluates ((program d).state (program d).first (wideStart queues.ret)) result ∧
    ticks=requests.time+fee+restore.time+mark.time+queues.time+result.time+12

variable {tags : Spine.Markers} {freshCache : Spine.Cache} {ticks : ℕ}
local notation "exec_" => Difference.Dispatch g links ids cache (Spine.address b.point c) (Spine.address b.point e)
  (inward view false c.point) (inward view true e.point) src d t v k.old k.fresh
  (TimeM.ret (Spine.rows patch.window.live)) (TimeM.ret (ReversePatch.packet zs))

theorem Difference.requests (emit : Emission patch d selected owners faces image route src) :
    src.direct.ret=(inner_).map (fun q => shells (image q)) ∧ src.direct.time≤12*n+21 := by
  obtain ⟨array,charge,phase,rfl⟩ := emit
  exact direct_requests (guardOf d selected owners) (publicEvent owners) faces image phase route

theorem Difference.dispatch_cost {read_ fee restore mark queues old fresh size n : ℕ}
    (a : read_≤12*n+21) (b : fee≤(measureCost+442)*size+1)
    (c : restore≤190*old+125*fresh+69) (d : mark≤26*fresh+27)
    (e : queues≤217*size+853) :
    read_+fee+restore+mark+queues+12≤12*n+6000*size+190*old+151*fresh+983 := by
  have small : measureCost+442≤5783 := by decide
  have bound := Nat.mul_le_mul_right size small
  omega

theorem Difference.Returned.dispatch (back : returned_) (x : geo_)
    (entry : BridgeEntry post prior v room) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (events : Recorded I whole) (seen : Spine.Labelled whole ids (publicAt addr))
    (emitted : Emission patch d selected owners faces image route src)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (image q))
    (hit : ∀q∈inner_,(image q).edges.Meets q.1)
    (fr : FringeInput part rv view lo hi T)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (phase : PhaseStream patch arr work) (reached : patch.old.Reached lo hi)
    (win : win_) (cv : Spine.Cover after_ rv' k.after) (valid : Links.Valid links k.after)
    (initial : Spine.Cached d g cache whole rv)
    (vg : Links.Valid g k.before)
    (before : Spine.Cover whole rv k.before)
    (split : k.fresh.Perm (patch.window.live.slots++zs.map ReversePatch.ready))
    (subset : zs.map ReversePatch.ready⊆ReversePatch.held rv')
    (once : ∀a : Spine.EdgeFields,
      Spine.BothEdges S T last.point (crossingPoints after_) a →
      Spine.Unique ((ReversePatch.held rv').flatMap (Spine.hits links a.moving)) ∧
      Spine.Unique (after_.slots.flatMap (Spine.hits links a.fixed))) :
    ∃tags updated ticks,exec_ tags updated result ticks ∧
      Spine.Labelled after_ tags (publicAt dest) ∧ Spine.Cached d links updated after_ rv' ∧
      ticks≤result.time+12*n+6000*(inner_).length+190*k.old.length+151*k.fresh.length+983 := by
  obtain ⟨eq,elapsed⟩ := Difference.requests emitted
  obtain ⟨labelled,registerFee⟩ := back.markers events (x.new_recorded legal gp ex) phase win fr.width cv valid seen
  obtain ⟨cached,restoreFee⟩ := back.refresh_data x entry gp ex pair hit fr bracket phase reached win cv valid
    initial vg before split subset once
  have passes := back.batch.run
  rw [←eq] at passes
  refine ⟨_,_,_,⟨u,_,_,fee,passes,rfl,rfl,back.public_.executes,rfl⟩,labelled,cached,?_⟩
  have bound := Difference.dispatch_cost elapsed back.batch.bill restoreFee registerFee back.queue
  omega

end DCH.Merger.Physical.PaperReplace
