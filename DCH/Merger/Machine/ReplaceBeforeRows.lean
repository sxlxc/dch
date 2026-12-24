module

public import DCH.Merger.Machine.ReplaceEntrySpace

/-! Resident private addresses before any source editing. Their disjointness is expressed entirely on the old merger. -/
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

structure ArchiveRow (was : Storage) (I : Inputs) (occupied : List ℕ)
    (prior : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (j : ℕ) : Prop where
  live : j∈was.keys
  reserved : j∉occupied
  apart : ∀q∈I.points,∀g,prior q g≠j
  dirOff : j≠dir
  events : ∀z∈I.eventSet,j≠addr z

local notation "saved_" => ArchiveRow was I foot_ prior dir addr

structure ArchiveRows (was : Storage) (I : Inputs) (d : Bool) (root l r : ℕ) (A B : List Cell) (es : List Item)
    (prior : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (G : Finset Shortcut)
    (start : ℕ) (priorRows : List SiteRow) (selected : Point→ℕ) (owners : Point→OwnerPair)
    (faces : Point→EndRow) : Prop where
  header : ArchiveRow was I (footprint root l r A B es) prior dir addr start
  sites : ∀row∈priorRows,ArchiveRow was I (footprint root l r A B es) prior dir addr row.addr
  located : ∀z∈finiteTags I,(owners z.point).publicId=addr z
  active : ∀z∈finiteTags I,(owners z.point).Active was
  pair : ∀z∈finiteTags I,∀g,ArchiveRow was I (footprint root l r A B es) prior dir addr ((owners z.point).cell g)
  cells : ∀k,registered I d k → ArchiveRow was I (footprint root l r A B es) prior dir addr (guardOf d selected owners k)
  idle : ∀k,registered I d k → read was (guardOf d selected owners k) 0=some .nil
  separate : ∀k,registered I d k → guardOf d selected owners k∉start::priorRows.map SiteRow.addr
  unique : ∀k,registered I d k → ∀j,registered I d j → guardOf d selected owners k=guardOf d selected owners j → k=j
  cols : ∀q,(faces q).column=q.1
  edges : ∀g : EdgeEquality (I.side (!d)).toFinset (I.side d).toFinset G,Facing g (faces g.point).pair
  stored : ∀q,finiteTag q∈finiteTags I → (faces q).Stored was
  privacy : ∀q,finiteTag q∈finiteTags I → ArchiveRow was I (footprint root l r A B es) prior dir addr (faces q).addr
  shells : ∀q,finiteTag q∈finiteTags I → ∀z∈(faces q).edge,z.1∈SharedHandle.Creation.cells d A B ∧ z.2∈SharedHandle.Creation.cells d A B

local notation "held_" => ArchiveRows was I d root l r A B es prior dir addr G start priorRows selected owners faces

theorem ArchiveRow.preserved {j} (row : saved_ j) (ent : BridgeEntry post prior v room)
    (rep : before_) (legal : LegalReplace I d p L) (input : InputBases was foot_ xs) :
    ReservedRow post v room dir addr j ∧ ∀f,read v.heap j f=read was j f := by
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨live,apart,eq⟩ := ent.old_private tab row.live row.reserved row.apart
  exact ⟨⟨live,post.old_public_away tab legal row.live row.reserved (input.outside row.live row.reserved),
    apart,row.dirOff,row.events⟩,eq⟩

theorem ArchiveRows.registries (rows : held_) (ent : BridgeEntry post prior v room)
    (rep : before_) (legal : LegalReplace I d p L) (input : InputBases was foot_ xs)
    (gp : GeneralPosition I.points) (ex : exclusive I) : index_ ∧ registry_ := by
  obtain ⟨_,tab⟩ := rep.ready
  have carry {j} (r : saved_ j) := r.preserved ent rep legal input
  have events := ent.protected_events tab legal gp ex rep.events (rep.public_bases input gp ex)
  refine ⟨⟨(carry rows.header).1,fun z m => (carry (rows.sites z m)).1,rows.located,?_,
    fun k m => (carry (rows.cells k m)).1,fun k m => ((carry (rows.cells k m)).2 _).trans (rows.idle k m),
    rows.separate,rows.unique⟩,⟨rows.cols,rows.edges,?_,fun q m => (carry (rows.privacy q m)).1,rows.shells⟩⟩
  · intro z mz
    have act := rows.active z mz
    have one := carry (rows.pair z mz false)
    have two := carry (rows.pair z mz true)
    have keep := (events.event z (Finset.mem_filter.mp mz).1).2.2.2.2
    refine ⟨⟨?_,(one.2 _).trans act.stored.second,two.1.live,act.stored.distinct⟩,
      fun g => ((carry (rows.pair z mz g)).2 _).trans (act.clear g)⟩
    rw [←rows.located z mz] at keep
    exact (keep 8).trans act.stored.root
  · intro q m
    have keep := (carry (rows.privacy q m)).2
    obtain ⟨den,pos,num,div⟩ := (rows.stored q m).column
    exact ⟨⟨den,pos,(keep _).trans num,(keep _).trans div⟩,fun g => (keep _).trans ((rows.stored q m).shells g)⟩

end DCH.Merger.Physical.PaperReplace
