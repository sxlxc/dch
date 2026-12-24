module

public import DCH.Merger.Machine.ReplaceBlankHoused

/-! Every station name, clipped contact and stored exit remains usable after a blank replacement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow} {ent : BridgeEntry post prior v room}
  {atlas : Atlas I (fun g => cells g A B)} {handle : ℕ} {reuse : Point → Option ℕ} {csp : ℕ}
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

variable {pub faces : Point → EndRow} {owners : Point → OwnerPair}
  {h : Storage} {es' : List Item} {dest : Tagged→ℕ} {start : ℕ} {priorRows : List SiteRow}
  {selected : Point→ℕ} {G : Finset Shortcut}
local notation "returned_" => Preserved post v room dir addr (publicEvent owners) h es' dest
local notation "input_" => OwnerInput post v start priorRows selected owners room dir addr
local notation "idx_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "reg_" => FaceRegistry post v room dir addr faces G
local notation "endRows" => footprint root l r (SplicePost.chain post false) (SplicePost.chain post true) es'
local notation "arrived" => ArchiveRow h (I.replace d p L) endRows room dir dest

variable {lo hi : Point} {ranges : List CutGuard}
local notation "quiet_" => SourceFace.Blank (SplicePost.view post) V T G ranges lo hi
local notation "newSrc" => fun g => cells g (SplicePost.chain post false) (SplicePost.chain post true)
local notation "afterRows" => ArchiveRows h (I.replace d p L) d root l r (SplicePost.chain post false)
  (SplicePost.chain post true) es' room dir dest G start priorRows selected owners faces

variable {table : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {whole : Sites table a b}
local notation "orig_" => guardOf d selected owners
local notation "tag_" => fun g : EdgeEquality S V G => faces (EdgeEquality.point g)
local notation "tagNext" => fun g : EdgeEquality S T G => faces (EdgeEquality.point g)
local notation "points_" => contactRooms I (J) room
local notation "domain_" => contactDomain I (J)
local notation "loc_" => onContacts I (J) p (SplicePost.loc post)
local notation "inc_" => onContacts I (J) p (fun x => room x true)
local notation "marked_" => MarkedSites v.heap faces (publicEvent owners) orig_ whole start priorRows points_ domain_ loc_ inc_ d

open Stations
variable {book : StationStore} {n : Names} {data : GuideFields}

theorem blank_marks (edit : quiet_) (whole : Sites table a b) (n : Names) :
    SameMarks n n whole (edit.sites whole) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · simp only [Stations.keys,List.map_cons,edit.key,blank_keys]
  intro a _ b _ eq
  have id_ : b=edit.site a :=
    SiteEnd.column_injective (congrArg Prod.fst ((station_point eq).trans (edit.point a).symm))
  rw [id_,exits,edit.toLeft,edit.toRight]
  rfl

theorem blank_guide (edit : quiet_) (line : StationLine book n.atSite n.port whole)
    (labels : data.exits.Valid n whole) (pins : Pinned whole n data.pins) :
    StationLine book n.atSite n.port (edit.sites whole) ∧ data.exits.Valid n (edit.sites whole) ∧
    Pinned (edit.sites whole) n data.pins := by
  have same := blank_marks edit whole n
  refine ⟨?_,same.labels labels,?_⟩
  · rw [station_iff,same.same]
    exact (station_iff whole).mp line
  intro z m col zone
  rw [edit.chain] at m
  rw [edit.point,edit.point] at col
  unfold forwardZone at zone
  rw [edit.discretized] at zone
  obtain ⟨e,land,pin⟩ := pins _ m col zone
  obtain ⟨e',now,hit⟩ := same.pin land
  exact ⟨e',now,pin.trans hit.symm⟩

end DCH.Merger.Physical.PaperReplace
