module

public import DCH.Merger.Machine.ReplaceBlankDirectory

/-! The directory still leads to live source cells in the returned state. Cached equality pointers work on both input sides. -/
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

theorem Preserved.marked (out : returned_) (edit : quiet_) (idx : idx_)
    (marked : marked_) (reg : reg_) (record : Recorded I whole)
    (same : finiteTags (J)=finiteTags I) (rows : afterRows) :
    MarkedSites h faces (publicEvent owners) orig_ (edit.sites whole) start priorRows newP
      (J).points (locate es') (fun q => room q true) d := by
  have sub : newP⊆points_ := by
    rintro _ ⟨q,m,rfl⟩
    exact ⟨q,Or.inr m,rfl⟩
  obtain ⟨_,_,image⟩ := out.renewed
  have routed {c} (m : c∈post.chain false++post.chain true) :
      Routing h (locate es') (fun q => room q true) c := image.route m
  have covered {u : EndRow} (held : ∃q,finiteTag q∈finiteTags I ∧ u=faces q)
      (pair : Cell×Cell) (m : pair∈u.edge) :
      Routing h (locate es') (fun q => room q true) pair.1 ∧
      Routing h (locate es') (fun q => room q true) pair.2 := by
    obtain ⟨q,mq,rfl⟩ := held
    have src := rows.shells q (same.symm ▸ mq) _ m
    exact ⟨routed (Retained.side_in src.1),routed (Retained.side_in src.2)⟩
  have site := marked.resident
  refine ⟨⟨blank_image edit site.image,out.directory edit idx marked reg record,site.unique,?_,
    out.incidence edit marked⟩,((out.row idx.header).2 0).trans marked.header,
    out.markers edit idx marked record same⟩
  intro z m
  have priv := (site.data z m).1
  refine ⟨fun a b eq => ⟨fun i => (priv _ _ eq).1 (sub i),fun i => (priv _ _ eq).2 (sub i)⟩,?_⟩
  intro a b eq u mu pair mp
  obtain ⟨i,j⟩ := record.endpoints site.image m eq
  rcases List.mem_cons.mp mu with rfl|m'
  · exact covered i pair mp
  obtain rfl := List.mem_singleton.mp m'
  exact covered j pair mp

theorem Preserved.cache (out : returned_) (ent : BridgeEntry post prior v room)
    (edit : quiet_) (marked : marked_)
    (before : EqualityFields was prior slots (fun g => cells g A B)) :
    EqualityFields h room (keptSlots d (logOf tagNext (edit.sites whole)) slots) newSrc := by
  obtain ⟨_,_,bridge⟩ := out.renewed
  intro g c m j
  have inside : c.point∈(J).points :=
    bridge.coordinates.mp (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=g) m))
  by_cases same : g=d
  · subst g
    rw [keptSlots,ite_eq_left rfl]
    exact (out.incidence edit marked).read inside j
  · have fixed : c∈cells g A B := by
      have eq : cells g (post.chain false) (post.chain true)=post.chain g := by cases g <;> rfl
      change c∈cells g (post.chain false) (post.chain true) at m
      rw [eq] at m
      simpa only [SplicePost.chain,patched,same,↓reduceIte] using m
    have point := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=g) fixed)
    rw [keptSlots,ite_eq_right same]
    exact (out.frame.slots _ inside (field g j) (by cases g <;> cases j <;> decide)).trans
      (ent.readRoom _ point true _ (by cases g <;> cases j <;> decide) _ (before _ _ fixed j))

end DCH.Merger.Physical.PaperReplace
