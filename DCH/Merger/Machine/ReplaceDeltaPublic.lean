module

public import DCH.Merger.Machine.ReplaceDeltaBatch
import Mathlib.Tactic

/-! The bridge archive supplies the original ids. Lookup uses only a bounded segment of the shared list. -/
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

def publicAt (addr : Tagged→ℕ) (q : Point) : EndRow := ⟨addr (finiteTag q),q.1,none⟩

def originalId (I : Inputs) (addr : Tagged→ℕ) (q : Point) :=
  if finiteTag q∈finiteTags I then some (addr (finiteTag q)) else none

def publicAfter (I : Inputs) (addr : Tagged→ℕ) (items : Point→ℕ) (q : Point) : EndRow :=
  if finiteTag q∈finiteTags I then publicAt addr q else ⟨items q,q.1,none⟩

theorem BridgeEntry.previous_column (entry : BridgeEntry post prior v room)
    (base : before_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (ex : exclusive I) (packet : PublicBases I xs dir addr)
    {q : Point} (m : finiteTag q∈finiteTags I) : Column v.heap ((publicAt addr q).addr,q.1) := by
  obtain ⟨_,tab⟩ := base.ready
  have mem := (Finset.mem_filter.mp m).1
  have keep := ((entry.protected_events tab legal gp ex base.events packet).event _ mem).2.2.2.2
  obtain ⟨b,pos,num,den⟩ := base.events.finite.column _ mem rfl
  exact ⟨b,pos,(keep 0).trans num,(keep 7).trans den⟩

variable {u : Mem} {items : Point→ℕ} {fee : ℕ}
local notation "pick_" => markerReader g ids (Spine.address b.point c) (Spine.address b.point e)
local notation "batch_" => Difference.Batch pick_ d v inner_ image (originalId I addr) u items fee
local notation "geo_" => WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch
local notation "pub_" => publicAfter I addr items
local notation "change_" => finiteTags (J) \ finiteTags I

theorem WindowGeometry.collect_public (x : geo_) (entry : BridgeEntry post prior v room)
    (base : before_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (packet : PublicBases I xs dir addr)
    (fr : FringeInput part rv view lo hi T) (shown : view.old∈upperVertices (S∪V : Finset Point))
    (held : Spine.Resident g whole rv) (seen : Spine.Labelled whole ids (publicAt addr))
    (phase : PhaseStream patch arr work)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (image q))
    (hit : ∀q∈inner_,(image q).edges.Meets q.1) :
    ∃u items fee,Difference.Batch pick_ d v inner_ image (originalId I addr) u items fee := by
  apply Difference.collect v d (interior_nodup _ phase.span)
  obtain ⟨_,tab⟩ := base.ready
  intro q m
  have old_ := x.repeated tab.legal legal gp gp' ex ex' (interior_right m)
  obtain ⟨pos,eq⟩ := (image q).edges.homogeneous (hit q m)
  have got := held.interior_marker fr shown seen patch m pos eq
  refine ⟨hit _ m,entry.cross_payload (pair _ m),?_,got.1.trans ?_,got.2.trans (by decide)⟩
  · intro j mj
    unfold originalId at mj
    split at mj
    · rename_i mem
      rw [←Option.some.inj mj]
      exact entry.previous_column base legal gp ex packet mem
    · cases mj
  · rw [if_congr old_ rfl rfl]
    unfold originalId
    split <;> rfl

theorem WindowGeometry.public_boundaries (x : geo_) (entry : BridgeEntry post prior v room)
    (base : before_) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (packet : PublicBases I xs dir addr)
    (phase : PhaseStream patch arr work)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (image q))
    (hit : ∀q∈inner_,(image q).edges.Meets q.1)
    (run : batch_) : entry.Boundaries (crossReturn t u) dir addr pub_ := by
  obtain ⟨_,tab⟩ := base.ready
  have prot := entry.protected_events tab legal gp ex base.events packet
  refine ⟨BridgeEntry.cross_frame prot run.alloc,fun _ => site_read run.alloc prot.directory.1 _,?_,?_⟩
  · intro z m
    simp only [publicAfter,publicAt,finite_as_tag m,m,↓reduceIte]
  · intro z mz
    obtain ⟨q,mq,rfl,absent⟩ := (x.inner_births phase tab.legal legal gp gp' ex ex' z).mp mz
    have miss : originalId I addr q=none := by simp [originalId,absent]
    have fresh := run.issued mq miss
    have wr := (run.data q mq).added miss
    change (pub_ q).addr∉v.heap.keys ∧ BirthFaces u.heap post.chain (pub_ q).addr q.1
    simp only [publicAfter,absent,↓reduceIte]
    exact ⟨fresh,(support_faces wr (pair q mq) (hit q mq)).1⟩

end DCH.Merger.Physical.PaperReplace
