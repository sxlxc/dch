module

public import DCH.Merger.Machine.ReplaceEntryImage

/-! Retain the doubly indexed guard list, crossing marks and both old endpoint paths at the heap where the phase results will be installed. -/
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

variable {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas
local notation "src_" => fun g => SharedHandle.Creation.cells g A B
local notation "foot_" => footprint root l r A B es

variable {ent : BridgeEntry post prior v room}
local notation "domain_" => contactDomain I (J)
local notation "points_" => contactRooms I (J) room
local notation "loc_" => onContacts I (J) p post.loc
local notation "inc_" => onContacts I (J) p (fun x => room x true)
local notation "joint_" => IncidenceSpace post room points_ domain_ loc_ inc_
local notation "layout_" => RetirementLayout post prior room

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {whole : Sites table a b}
  {selected : Point→ℕ} {start : ℕ} {priorRows : List SiteRow} {owners : Point→OwnerPair} {faces : Point→EndRow}
local notation "orig_" => guardOf d selected owners
local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "registry_" => FaceRegistry post v room dir addr faces G
local notation "marked_" => MarkedSites v.heap faces (publicEvent owners) orig_ whole start priorRows points_ domain_ loc_ inc_ d
local notation "held_" => ArchiveRows was I d root l r A B es prior dir addr G start priorRows selected owners faces
local notation "tag_" => fun g : EdgeEquality S V G => faces (EdgeEquality.point g)
local notation "log_" => logOf tag_ whole
local notation "prevD" => SetLike.coe (Inputs.points I)
local notation "prevP" => (fun q => prior q true) '' prevD
local notation "prior_" => MarkedSites was faces (publicEvent owners) orig_ whole start priorRows
  prevP prevD (locate es) (fun q => prior q true) d

theorem BridgeEntry.sites (ent : BridgeEntry post prior v room) (rep : before_)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (input : InputBases was foot_ xs) (stored : held_) (before : prior_) (record : Recorded I whole)
    (space : joint_) : marked_ := by
  obtain ⟨_,tab⟩ := rep.ready
  have events := ent.protected_events tab legal gp ex rep.events (rep.public_bases input gp ex)
  obtain ⟨_,rows⟩ := stored.registries ent rep legal input gp ex
  have preserve {j} (r : ArchiveRow was I foot_ prior dir addr j) := r.preserved ent rep legal input
  have same (z) (m : z∈priorRows) := (preserve (stored.sites z m)).2
  have first := (preserve stored.header).2
  have priorSites := before.resident
  have image := priorSites.image
  have route {u : EndRow} (saved : ∃q,finiteTag q∈finiteTags I ∧ u=faces q) :
      u.addr∉points_ ∧ u.Stored v.heap ∧ ∀z∈u.edge,
        Routing v.heap loc_ inc_ z.1 ∧ Routing v.heap loc_ inc_ z.2 := by
    obtain ⟨q,m,rfl⟩ := saved
    refine ⟨(rows.privacy q m).off_P space.backed,rows.stored q m,?_⟩
    intro z mz
    have shells := rows.shells _ m z mz
    exact ⟨ent.saved_route rep (Retained.side_in shells.1),ent.saved_route rep (Retained.side_in shells.2)⟩
  have crossing {key} (m : key∈whole.records.map ownerKey) {q} (mq : q∈crossingOf key) :
      (publicEvent owners q).addr∉points_ ∧
        ∀f,read v.heap (publicEvent owners q).addr f=read was (publicEvent owners q).addr f := by
    have mem := record.marker m mq
    have e := events.event (finiteTag q) (Finset.mem_filter.mp mem).1
    have id : (publicEvent owners q).addr=addr (finiteTag q) := stored.located _ mem
    rw [id]
    exact ⟨fun ⟨x,_,h⟩ => e.2.2.2.1 x true h,e.2.2.2.2⟩
  refine ⟨⟨image,⟨?_,(first 1).trans priorSites.directory.initial,?_⟩,priorSites.unique,?_,
    ent.cache rep stored before⟩,(first 0).trans before.header,?_⟩
  · apply transportPairs priorSites.directory.names
    intro j mj i _ prev
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mj
    exact ((preserve (stored.cells _ (record.register mz))).2 8).trans prev
  · apply keepStream priorSites.directory.links same
    intro z m u w eq
    obtain ⟨i,j⟩ := record.endpoints image m eq
    exact ⟨(route i).2.1,(route j).2.1⟩
  · intro z m
    constructor
    · intro u w eq
      obtain ⟨i,j⟩ := record.endpoints image m eq
      exact ⟨(route i).1,(route j).1⟩
    · intro u w eq f mf k mk
      obtain ⟨i,j⟩ := record.endpoints image m eq
      rcases List.mem_cons.mp mf with rfl|m'
      · exact (route i).2.2 k mk
      · obtain rfl := List.mem_singleton.mp m'
        exact (route j).2.2 k mk
  · apply transportPairs before.marks
    intro key mk z mz prev
    refine ⟨(preserve (stored.sites _ mz)).1.off_P space.backed,
      (same _ mz 4).trans prev.publicId,?_,fun q m => (prev.next q m).copy ((crossing mk m).2 1)⟩
    intro q m
    obtain ⟨away,frame⟩ := crossing mk m
    obtain ⟨_,w,pos,num,den⟩ := prev.crossing q m
    exact ⟨away,w,pos,(frame _).trans num,(frame _).trans den⟩

end DCH.Merger.Physical.PaperReplace
