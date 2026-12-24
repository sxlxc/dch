module

public import DCH.Merger.Machine.ReplaceBlankFaces

/-! Equality signs, row images and incidence writes are identical on the original site list and the reinterpreted one. -/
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

theorem blank_image (edit : quiet_) (old : SiteImage tag_ whole priorRows) :
    SiteImage tagNext (edit.sites whole) priorRows := by
  induction old with
  | nil => exact .nil _
  | forward row nil_ saved sound width _ ih =>
    exact .forward row nil_ (edit.saved saved) _ _ ih
  | reverse row ends width neg _ ih =>
    exact .reverse row ends _ _ ih

variable (faces whole) in
theorem blank_log (edit : quiet_) :
    logOf tagNext (edit.sites whole)=logOf tag_ whole := by
  induction whole with
  | done => rfl
  | @step p q z c tail ih =>
    cases c with
    | forward => exact ih
    | reverse e f width neg =>
      simp only [logOf,SourceFace.Blank.sites,SourceFace.Blank.cell,LostEquality.rows,
        boundary,List.map_append] at ih ⊢
      refine congrArg₂ List.append ?_ ih
      have p : (edit.equality e).point=e.point := rfl
      have q : (edit.equality f).point=f.point := rfl
      rw [p,q]
      cases (faces e.point).pair <;> cases (faces f.point).pair <;>
        simp only [writeLeft,writeRight,p,q] <;> (first | rfl | split_ifs <;> rfl)

theorem blank_names (edit : quiet_) (whole : Sites table a b) (owner : SiteKey → ℕ) :
    (edit.site a::(edit.sites whole).records).map (fun z => owner (ownerKey z))=
      (a::whole.records).map (fun z => owner (ownerKey z)) := by
  simp only [edit.records,List.map_cons,List.map_map,Function.comp_def,edit.key]

theorem blank_keys (edit : quiet_) (whole : Sites table a b) :
    (edit.sites whole).records.map ownerKey=whole.records.map ownerKey := by
  simp only [edit.records,List.map_map,Function.comp_def,edit.key]

end DCH.Merger.Physical.PaperReplace
