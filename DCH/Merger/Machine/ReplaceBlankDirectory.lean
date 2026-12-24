module

public import DCH.Merger.Machine.ReplaceBlankLog

/-! The old directory, public equality names and private rows still form the image of the reinterpreted certificate. No links are written by either certificate phase. -/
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

local notation "newP" => (fun q => room q true) '' (SetLike.coe (Inputs.points J))
local notation "beforeKeys" => List.map ownerKey (Sites.records whole)
local notation "tagLog" => logOf tag_ whole

theorem Preserved.directory (out : returned_) (edit : quiet_) (idx : idx_)
    (marked : marked_) (reg : reg_) (record : Recorded I whole) :
    EqualityIndex.Directory h (fun e => orig_ (ownerKey e)) (edit.sites whole) start priorRows := by
  have first := (out.row idx.header).2
  have site := marked.resident
  refine ⟨?_,(first 1).trans site.directory.initial,?_⟩
  · rw [blank_names]
    apply transportPairs site.directory.names
    intro j mj i _ prev
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mj
    exact ((out.row (idx.cells _ (record.register mz))).2 8).trans prev
  · apply keepStream site.directory.links (fun z m => (out.row (idx.sites z m)).2)
    intro z m a b eq
    obtain ⟨⟨q,mq,rfl⟩,⟨w,mw,rfl⟩⟩ := record.endpoints site.image m eq
    exact ⟨out.stored (reg.privacy _ mq) (reg.stored _ mq),out.stored (reg.privacy _ mw) (reg.stored _ mw)⟩

theorem Preserved.markers (out : returned_) (edit : quiet_) (idx : idx_)
    (marked : marked_) (record : Recorded I whole) (same : finiteTags (J)=finiteTags I) :
    Marks h newP (publicEvent owners) ((edit.sites whole).records.map ownerKey) priorRows := by
  have sub : newP⊆points_ := by
    rintro _ ⟨q,m,rfl⟩
    exact ⟨q,Or.inr m,rfl⟩
  rw [blank_keys]
  apply transportPairs marked.marks
  intro key mk row mr prev
  have copy (q) (mq : q∈crossingOf key) :
      Column h ((publicEvent owners q).addr,(publicEvent owners q).column) ∧
      RefAt h (publicEvent owners q).addr := by
    have mem : finiteTag q∈finiteTags (J) := same.symm ▸ record.marker mk mq
    obtain ⟨link,keep⟩ := out.frame.event _ mem
    change (publicEvent owners q).addr=dest (finiteTag q) at link
    rw [←link] at keep
    exact keep (prev.crossing _ mq).2 (prev.next _ mq)
  exact ⟨fun m => prev.sitePrivate (sub m),((out.row (idx.sites _ mr)).2 4).trans prev.publicId,
    fun q mq => ⟨fun m => (prev.crossing _ mq).1 (sub m),(copy _ mq).1⟩,fun q mq => (copy _ mq).2⟩

theorem Preserved.incidence (out : returned_) (edit : quiet_) (marked : marked_) :
    EqualityIndex.Cache h (J).points (fun q => room q true) d (logOf tagNext (edit.sites whole)) := by
  rw [blank_log]
  intro q mq g
  have domain : q∈domain_ := Or.inr mq
  have keep := marked.resident.incidence q domain g
  simp only [onContacts,domain,↓reduceIte] at keep
  have same := out.frame.slots q mq (field d g) (by cases d <;> cases g <;> decide)
  exact ⟨fun i m => same.trans (keep.1 i m),fun no => same.trans (keep.2 no)⟩

end DCH.Merger.Physical.PaperReplace
