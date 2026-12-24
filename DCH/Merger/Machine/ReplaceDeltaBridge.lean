module

public import DCH.Merger.Machine.ReplaceDeltaPrepare
public import DCH.Merger.Machine.ReplaceSharedFrame
public import DCH.Merger.Machine.ReplaceSearchLog
import Mathlib.Tactic

/-! From the two phase patch and a public bridge image to a renewed bridge image. The space identity cancels all temporary event allocations. -/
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
  {es' : List Item} {dest : Tagged→ℕ} {now : Ray→Option RayRow} {next : Atlas (J) nextSrc}

structure Difference.Returned (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (patch : ArchivePatch part after_ n) (rv : Opposite (K:=K) prevTab whole.bands)
    (rv' : Opposite (K:=K) nextTab after_.bands) (g : Links.Store) (ids : Spine.Markers)
    (view : SpliceView) (image : Point→Proposal) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ)
    (u : Mem) (items : Point→ℕ) (fee csp : ℕ) (result : CallResult (Difference.State d))
    (loc : LocatorTable) (es' : List Item) (dest : Tagged→ℕ) (now : Ray→Option RayRow)
    (next : Atlas (J) (fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true))) : Prop where
  batch : Difference.Batch (markerReader g ids (Spine.address b.point c) (Spine.address b.point e)) d v (EqualityIndex.interior patch.window.live) image (originalId I addr) u items fee
  public_ : PublicReturn post room dir addr (Difference.program d) (wideStart (Difference.prepare g ids (Spine.address b.point c) (Spine.address b.point e) (inward view false c.point) (inward view true e.point) (crossReturn t u) (List.map items (EqualityIndex.interior patch.window.live))).ret) result loc
  ready : BridgeImage result.state.heap (J) root l r (post.chain false) (post.chain true) es' room dir dest now next
  located : ∀q∈(J).points,locate es' q=post.loc q
  common : ∀a∈I.eventSet,a∈(J).eventSet → dest a=addr a
  event : ∀z∈finiteTags (J),(publicAfter I addr items z.point).addr=dest z
  slots_kept : ∀q∈(J).points,∀f : Fin F,4≤f.val →
    read result.state.heap (room q true) f=read v.heap (room q true) f
  queue : (Difference.prepare g ids (Spine.address b.point c) (Spine.address b.point e) (inward view false c.point) (inward view true e.point) (crossReturn t u) (List.map items (EqualityIndex.interior patch.window.live))).time≤217*(EqualityIndex.interior patch.window.live).length+853
  time : result.time+repairPotential (J) (Sites.selected after_ ∪ Finset.image PointCertificate.origin (Opposite.selections rv')) csp≤repairPotential I (Sites.selected whole ∪ Finset.image PointCertificate.origin (Opposite.selections rv)) csp+
    repairConstant csp*(1+L.length+result.output.length)
  peak : result.peak≤u.size+4+result.output.length
  balance : result.state.heap.keys.card+I.eventSet.card+5+(bankIds post.bank).length=
    v.size+(J).eventSet.card
  log : SearchLog post v room dir addr result.state.heap

local notation "returned_" => Difference.Returned post v patch rv rv' g ids view image room dir addr
  u items fee csp result loc es' dest now next

theorem WindowGeometry.bridge (x : geo_) (entry : BridgeEntry post prior v room)
    (base : before_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (packet : PublicBases I xs dir addr)
    (events : Recorded I whole)
    (fr : FringeInput part rv view lo hi T) (shown : view.old∈upperVertices (S∪V : Finset Point))
    (held : Spine.Resident g whole rv) (seen : Spine.Labelled whole ids (publicAt addr))
    (phase : PhaseStream patch arr work) (reached : patch.old.Reached lo hi)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (image q))
    (hit : ∀q∈inner_,(image q).edges.Meets q.1)
    (gone : p∉(J).points)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' volume saved csp) :
    ∃u items fee result loc es' dest now next,
      Difference.Returned post v patch rv rv' g ids view image room dir addr
        u items fee csp result loc es' dest now next := by
  obtain ⟨_,tab⟩ := base.ready
  obtain ⟨u,items,fee,run⟩ := x.collect_public entry base legal gp gp' ex ex' packet fr shown held seen phase pair hit
  obtain ⟨input,fing,bounds,done,time⟩ := x.prepare entry base legal gp gp' ex ex' packet events
    fr shown held seen phase reached bracket pair hit run
  obtain ⟨ans,loc,exec,renewed,back,valid,readable,points,report,stable,bases,cost,peak,space⟩ :=
    input.return_call base legal gone gp gp' ex ex' packet marks fing _ _ bill.selections csp
      (fun _ => .nil) (fun _ => .nil) _ _ (Routine.skip_runs _)
  obtain ⟨es',dest,now,next,ready_,locs,common,frame⟩ :=
    back.shared base legal gone gp gp' ex ex' packet marks bounds done
  have size : (Difference.prepare g ids (Spine.address b.point c) (Spine.address b.point e) (inward view false c.point) (inward view true e.point) (crossReturn t u) (List.map items (EqualityIndex.interior patch.window.live))).ret.size=u.size := congrArg Finset.card done.keys
  rw [size] at space
  rw [Nat.zero_add] at cost
  refine ⟨u,items,fee,ans,loc,es',dest,now,next,run,⟨exec,renewed,valid,readable,points,report,stable,bases⟩,
    ready_,locs,common,fun z m => (frame.event z m).1,?_,time,cost,?_,?_,⟨prior,entry,_,old,_,_,input,back⟩⟩
  · intro q m f high
    have prot := entry.protected_events tab legal gp ex base.events packet
    have live := entry.allRooms q true
    have away := done.avoids bounds live
      (fun z mz => (prot.event z (Finset.mem_filter.mp mz).1).2.2.2.1 q true)
    exact (frame.slots q m f high).trans ((done.writes.frame _ _ (.inl (by simp))
      (.inr (by omega)) (.inl (by simp)) (.inl away)).trans (site_read run.alloc live f))
  · change ans.peak≤max (Difference.prepare g ids (Spine.address b.point c) (Spine.address b.point e) (inward view false c.point) (inward view true e.point) (crossReturn t u) (List.map items (EqualityIndex.interior patch.window.live))).ret.size ((Difference.prepare g ids (Spine.address b.point c) (Spine.address b.point e) (inward view false c.point) (inward view true e.point) (crossReturn t u) (List.map items (EqualityIndex.interior patch.window.live))).ret.size+4+ans.output.length) at peak
    omega
  · have card : (change_).card=(Difference.records (Difference.names (publicAfter I addr items)) (Difference.changedPoints inner_ removed_)).length := by
      rw [←done.delta.freshLabels,List.toFinset_card_of_nodup done.delta.freshOnce]
      simp [labelled]
    rw [x.public_size run tab.legal legal gp gp' ex ex' phase,card] at space
    exact Nat.add_right_cancel (space.trans (Nat.add_right_comm _ _ _))

end DCH.Merger.Physical.PaperReplace
