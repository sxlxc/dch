module

public import DCH.Merger.Machine.ReplaceBlankShells

/-! Reassemble the stationary certificate, private rows and event lookup table on the actual returned heap. -/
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

theorem Preserved.housed (out : returned_) (edit : quiet_) (initial : input_)
    (ent : BridgeEntry post prior v room) (eqs : EqualityFields was prior slots (fun g => cells g A B))
    (marked : marked_) (reg : reg_) (record : Recorded I whole)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V))
    (same : finiteTags (J)=finiteTags I) (legal : LegalReplace I d p L)
    (gp' : GeneralPosition (J).points) (ex' : exclusive (J)) (gone : p∉(J).points)
    (domain : InteriorDomain S T a.point b.point) :
    ∃img : SourceImage (J),Housed img d (edit.sites whole) start priorRows selected owners faces ∧
      img.heap=h ∧ img.root=root ∧ img.l=l ∧ img.r=r ∧ img.dir=dir ∧ img.room=room ∧
      img.A=post.chain false ∧ img.B=post.chain true ∧ img.es=es' ∧ img.addr=dest := by
  obtain ⟨rays,next,bridge⟩ := out.renewed
  let img : SourceImage (J) :=
    ⟨h,root,l,r,post.chain false,post.chain true,es',room,dir,dest,rays,next,
      keptSlots d (logOf tagNext (edit.sites whole)) slots⟩
  have rows := out.registry initial reg edit cuts same legal gp' ex' gone
  exact ⟨img,⟨(fixed_source ..).symm,bridge,out.cache ent edit marked eqs,rows,initial.retain_layout same,
    out.marked edit initial.index marked reg record same rows,
    by rw [edit.point,edit.point];exact domain,fun k m => (cuts k m).shrink Set.Subset.rfl edit.shrinking⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end DCH.Merger.Physical.PaperReplace
