module

public import DCH.Merger.Machine.ReplaceDeltaTags
import Mathlib.Tactic

/-! The old marker walk and the callback use the same names at retained events. Their two interior lists have valid columns in the actual post-callback heap. -/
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

theorem RecordTrace.Valid.identify (run : traced_) (events : Recorded I whole)
    (oldMarks : beforeMarks)
    (phase : PhaseStream patch arr work) :
    Difference.Identified tr.cross.heap S idOf removed_ ∧
    Difference.Identified tr.cross.heap S idOf inner_ ∧
    (removed_).map (fun q => (publicEvent owners q).addr)=(removed_).map idOf ∧
    (replyIds replies_).ret=(inner_).map idOf ∧ (removed_).length≤25 := by
  have width : patch.old.low.point.1<patch.old.high.point.1 := by
    rw [←patch.lowColumn,←patch.highColumn];exact phase.span
  have members (q) (m : q∈removed_) : q∈whole.rightCrossings := by
    obtain ⟨z,mz,hit⟩ := List.mem_filterMap.mp (interior_right m)
    refine List.mem_filterMap.mpr ⟨_,?_,hit⟩
    rw [patch.old.localPart.same,Sites.append_records,Sites.append_records]
    exact List.mem_append_right _ (List.mem_append_left _ mz)
  have same (q) (m : q∈removed_) : (publicEvent owners q).addr=(idOf) q := by
    obtain ⟨z,mz,hit⟩ := List.mem_filterMap.mp (members _ m)
    cases z with
    | selected => simp [ownerKey,crossingOf] at hit
    | equality e =>
      obtain rfl : e.point=q := by simpa [ownerKey,crossingOf] using hit
      have key := events e (.tail _ mz)
      simp only [Difference.names,publicEvent,publishedPairs,key,↓reduceIte]
  refine ⟨⟨interior_nodup _ width,?_,fun _ m => right_eq (interior_right m)⟩,
    ⟨interior_nodup _ phase.span,?_,fun _ m => right_eq (interior_right m)⟩,
    List.map_congr_left same,?_,?_⟩
  · intro q m
    rw [←same q m]
    exact ((Marks.allocated run.resolve.alloc oldMarks).crossing (fun _ => rfl) (members _ m)).2.1
  · intro q m
    have col := (run.resolve.data q m).column
    rw [run.bindings _ m] at col
    exact col
  · rw [(reply_ids _).1,List.map_map]
    exact List.map_congr_left fun q m => congrArg OwnerPair.publicId (run.bindings q m)
  · have bound := phase.oldSize
    unfold EqualityIndex.interior
    refine (List.length_filterMap_le ..).trans ?_
    rw [List.length_dropLast]
    omega

end DCH.Merger.Physical.PaperReplace
