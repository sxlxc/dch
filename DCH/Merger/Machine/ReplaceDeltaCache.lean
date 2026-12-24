module

public import DCH.Merger.Machine.ReplaceDeltaBridge
public import DCH.Merger.Machine.ReplaceLostRefresh
import Mathlib.Tactic

/-! Cache both sets of adjacent source edges from the same callback. Refresh only fingers whose slots moved. -/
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

theorem Difference.edge_data (entry : BridgeEntry post prior v room)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (image q))
    (hit : ∀q∈inner_,(image q).edges.Meets q.1) : Spine.ContainsEdges S T inner_ data_ := by
  intro q m
  have movable := entry.scene.points d
  have fixed := entry.scene.points (!d)
  rw [fixedSide] at fixed
  have pair := pair _ m
  have touch := hit _ m
  cases d
  · exact ⟨⟨_,_,rfl,source_adjacent pair.left movable touch.1.1,touch.1.1⟩,
      ⟨_,_,rfl,source_adjacent pair.right fixed touch.1.2,touch.1.2⟩⟩
  · exact ⟨⟨_,_,rfl,source_adjacent pair.right movable touch.1.2,touch.1.2⟩,
      ⟨_,_,rfl,source_adjacent pair.left fixed touch.1.1,touch.1.1⟩⟩


def Difference.refresh (g links : Links.Store) (cache : Spine.Cache) (heap : Storage) (d : Bool)
    (answers : List Answer) (spent fresh front back : Tape) : TimeM ℕ Spine.Cache := do
  TimeM.tick 4
  let pairs ← Spine.attachEdges links heap cache.edges fresh answers
  let regs ← Spine.refreshSlots d g links cache.edges pairs cache.regs spent front back
  return ⟨pairs,regs⟩

theorem Difference.Returned.refresh_data (back : returned_) (x : geo_)
    (entry : BridgeEntry post prior v room)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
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
    let out := Difference.refresh g links cache u.heap d rows_ k.old k.fresh
      (Spine.rows patch.window.live).ret (ReversePatch.packet zs).ret
    Spine.Cached d links out.ret after_ rv' ∧ out.time≤190*k.old.length+125*k.fresh.length+69 := by
  have rows (q) (m : q∈inner_) : Column u.heap (items q,q.1) := (back.batch.data q m).column
  have full (z : EdgeEquality S T G)
      (range : patch.low.point.1<z.point.1 ∧ z.point.1<patch.high.point.1) : z.point∈inner_ := by
    rw [patch.lowColumn,patch.highColumn] at range
    exact x.complete_face gp ex range
  obtain ⟨both,moving,fixed,cost⟩ :=
    Spine.attach_edited win phase fr bracket full cv valid initial.paired (Difference.edge_data entry pair hit) rows
  obtain ⟨result,charge⟩ := initial.stored.refresh fr phase reached win before cv vg valid
    split subset (once _ both) moving fixed
  simp only [Difference.refresh,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.ret_pure,
    TimeM.time_pure,(Spine.rows_read _).1,(ReversePatch.prepare _).1]
  exact ⟨⟨both,result⟩,by omega⟩

end DCH.Merger.Physical.PaperReplace
