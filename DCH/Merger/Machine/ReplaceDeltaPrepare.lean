module

public import DCH.Merger.Machine.ReplaceDeltaIdentity
import Mathlib.Tactic

/-! The bounded walk over retired slots and the batch of live ids determine both public event queues. No private header is read or written. -/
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

def Difference.prepare (g : Links.Store) (ids : Spine.Markers) (l r : Links.Ref)
    (left right : Bool) (s : Mem) (answers : List ℕ) : TimeM ℕ Mem := do
  TimeM.tick 4
  let before ← Spine.retired g ids l r left right
  Difference.commit s before answers

theorem BridgeEntry.no_header (entry : BridgeEntry post prior v room)
    (prot : entry.ProtectedEvents dir addr) : entry.CommitLayout dir addr ∅ (fresh v) [] := by
  have away (i) (m : i∈v.heap.keys) : i≠fresh v := fun eq => fresh_unused v (eq ▸ m)
  exact ⟨fun i m => ⟨by simp,away i (entry.public_live m),by simp⟩,
    fun q => ⟨by simp,fun g => away _ (entry.allRooms q g)⟩,
    fun z m => ⟨by simp,away _ (prot.event z m).1⟩,by simp,away _ prot.directory.1,by simp⟩

local notation "heads_" => Difference.prepare g ids (Spine.address b.point c) (Spine.address b.point e)
  (inward view false c.point) (inward view true e.point) (crossReturn t u) (List.map items inner_)

theorem WindowGeometry.prepare (x : geo_) (entry : BridgeEntry post prior v room)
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
    (run : batch_) :
    let call := heads_
    entry.MarkedDelta call.ret dir addr old goneRows bornRows ∧
      (∀i,read call.ret.heap dir (rayField i)=read v.heap dir (rayField i)) ∧
      entry.Boundaries (crossReturn t u) dir addr pub_ ∧
      Committed I (J) d (crossReturn t u) call.ret ∅ (fresh v) [] pub_ goneRows bornRows ∧
      call.time≤217*(inner_).length+853 := by
  obtain ⟨_,tab⟩ := base.ready
  obtain ⟨prev,next,keep,added,cap⟩ := run.identified entry base legal gp ex packet events phase
  rw [patch.lowColumn,patch.highColumn] at bracket
  obtain ⟨issued,charge⟩ := held.retired fr shown seen patch.old reached bracket
  rw [keep] at issued
  obtain ⟨lost,born⟩ := x.inside_delta phase tab.legal legal gp gp' ex ex'
  have eq : ((J).side (!d)).toFinset=S := by cases d <;> rfl
  rw (occs := .pos [1]) [←eq] at prev next
  obtain ⟨done,bill⟩ := Difference.publish (s:=crossReturn t u) (d:=d)
    (pub:=pub_) (fresh v) prev next lost born cap
  have bounds := x.public_boundaries entry base legal gp gp' ex ex' packet phase pair hit run
  have layout := entry.no_header (entry.protected_events tab legal gp ex base.events packet)
  obtain ⟨dispatch_,fing_⟩ := done.marked bounds base legal gp ex packet layout
  simp only [Difference.prepare,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,issued,added]
  exact ⟨dispatch_,fing_,bounds,done,by omega⟩

end DCH.Merger.Physical.PaperReplace
