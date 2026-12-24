module

public import DCH.Merger.Machine.ReplaceDeltaIdentify
import Mathlib.Tactic

/-! Use the two local walks to supply the bridge dispatcher directly. No old site-list traversal, private stamp installation or lookup at a far endpoint occurs in this program. -/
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

variable {P : Set ℕ}
local notation "beforeMarks" => Marks v.heap P (publicEvent owners) (whole.records.map ownerKey) priorRows
local notation "idOf" => Difference.names trPublic
local notation "goneRows" => Difference.records idOf (Difference.changedPoints removed_ inner_)
local notation "bornRows" => Difference.records idOf (Difference.changedPoints inner_ removed_)

def Difference.heads (g : Links.Store) (ids : Spine.Markers) (l r : Links.Ref)
    (left right : Bool) (s : Mem) (replies : List EqualityIndex.Reply) : TimeM ℕ Mem := do
  TimeM.tick 4
  let before ← Spine.retired g ids l r left right
  let after_ ← replyIds replies
  Difference.commit s before after_

local notation "heads_" => Difference.heads g ids (Spine.address b.point c) (Spine.address b.point e)
  (inward view false c.point) (inward view true e.point) (crossReturn t (RecordTrace.cross tr)) replies_

theorem RecordTrace.Valid.direct_heads (run : traced_) (entry : BridgeEntry post prior v room)
    (base : before_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (packet : PublicBases I xs dir addr)
    (index : GuardRegistry post v room dir addr start priorRows selected owners)
    (events : Recorded I whole) (oldMarks : beforeMarks)
    (fr : FringeInput part rv view lo hi T) (shown : view.old∈upperVertices (S∪V : Finset Point))
    (held : Spine.Resident g whole rv) (seen : Spine.Labelled whole ids (publicEvent owners))
    (phase : PhaseStream patch arr work) (reached : patch.old.Reached lo hi)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1) :
    let call := heads_
    entry.MarkedDelta call.ret dir addr old goneRows bornRows ∧
      (∀i,read call.ret.heap dir (rayField i)=read v.heap dir (rayField i)) ∧
      call.ret.heap.keys=tr.cross.heap.keys ∧ call.time≤223*(inner_).length+854 := by
  obtain ⟨_,tab⟩ := base.ready
  obtain ⟨prev,next,keep,fresh,cap⟩ := run.identify events oldMarks phase
  rw [patch.lowColumn,patch.highColumn] at bracket
  obtain ⟨issued,charge⟩ := held.retired fr shown seen patch.old reached bracket
  rw [keep] at issued
  have x := tr.plan.toWindowGeometry
  obtain ⟨lost,born⟩ := x.inside_delta phase tab.legal legal gp gp' ex ex'
  have eq : ((J).side (!d)).toFinset=S := by cases d <;> rfl
  rw (occs := .pos [1]) [←eq] at prev next
  obtain ⟨done,bill⟩ := Difference.publish (s:=crossReturn t tr.cross) (d:=d)
    (pub:=trPublic) tr.plan.start prev next lost born cap
  have bounds := x.cross_boundaries phase tab.legal legal gp gp' ex ex'
    (entry.protected_events tab legal gp ex base.events packet)
    index.located run.pair run.hit run.resolve
  have sep := run.layout.header
  have layout : entry.CommitLayout dir addr ∅ tr.plan.start [] := by
    refine ⟨fun i m => ⟨by simp,fun eq => sep.1 (eq ▸ m),by simp⟩,
      fun q => ⟨by simp,sep.2.1 q⟩,fun z m => ⟨by simp,(sep.2.2.2.1 z m).symm⟩,
      by simp,sep.2.2.1.symm,by simp⟩
  obtain ⟨dispatch_,fing_⟩ := done.marked bounds base legal gp ex packet layout
  simp only [Difference.heads,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,issued,fresh,
    (reply_ids _).2,List.length_map]
  exact ⟨dispatch_,fing_,done.keys,by omega⟩

end DCH.Merger.Physical.PaperReplace
