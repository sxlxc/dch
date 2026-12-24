module

public import DCH.Merger.Machine.ReplaceBeforeRows

/-! Transport saved endpoint routes and the two incidence slots through source replacement and room allocation. -/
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
local notation "held_" => ArchiveRows was I d root l r A B es prior dir addr G start priorRows selected owners faces
local notation "tag_" => fun g : EdgeEquality S V G => faces (EdgeEquality.point g)
local notation "log_" => logOf tag_ whole
local notation "prevD" => SetLike.coe (Inputs.points I)
local notation "prevP" => (fun q => prior q true) '' prevD
local notation "prior_" => MarkedSites was faces (publicEvent owners) orig_ whole start priorRows
  prevP prevD (locate es) (fun q => prior q true) d

theorem BridgeEntry.saved_route (ent : BridgeEntry post prior v room) (rep : before_)
    {c : Cell} (m : c∈A++B) : Routing v.heap loc_ inc_ c := by
  obtain ⟨pay,back⟩ := post.oldSources c m
  have mp := List.mem_map_of_mem (f:=Cell.point) m
  have here : c.point∈domain_ := Or.inl (rep.coordinates.mp mp)
  have slots_ := ent.oldRooms c.point mp
  have occupied (i : ℕ) (mem : i∈foot_) (live : i∈t.heap.keys) (f : Fin 9) (nf : f≠7) :=
    ent.foreign i live f nf (.inr (fun x hx g eq => rep.private_ x hx g (eq ▸ mem)))
  have shell : c.addr∈foot_ := by
    simp only [footprint,List.mem_cons,List.mem_append]
    exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem m)))))
  have base : c.base∈foot_ := by
    simp only [footprint,List.mem_cons,List.mem_append]
    exact .inr (.inr (.inr (.inl (.inr (List.mem_map_of_mem m)))))
  have alive : c.base∈t.heap.keys := by
    obtain ⟨row,lk,_,_⟩ := pay.2
    exact Finmap.mem_of_lookup_eq_some lk
  have fixed := occupied _ shell (Retained.read_live pay.1)
  constructor
  · exact ⟨(fixed 0 (by decide)).trans pay.1,
      base_copy pay.2 (fun f hf => occupied _ base alive f (by rcases hf with rfl|rfl <;> decide))⟩
  · simp only [onContacts,here,↓reduceIte]
    exact (fixed 2 (by decide)).trans back
  · simpa only [onContacts,here,↓reduceIte] using slots_.first
  · simpa only [onContacts,here,↓reduceIte] using slots_.resident true

theorem BridgeEntry.cache (ent : BridgeEntry post prior v room) (rep : before_)
    (rows : held_) (priorSites : prior_) : EqualityIndex.Cache v.heap domain_ inc_ d log_ := by
  intro x m g
  have xmem := m
  simp only [onContacts,xmem,↓reduceIte]
  by_cases member : x∈I.points
  · have carry (w : Word) (rd : read was (prior x true) (field d g)=some w) :=
      ent.readRoom x (rep.coordinates.mpr member) true (field d g) (by cases d <;> cases g <;> decide) w rd
    have old := priorSites.resident.incidence x member g
    exact ⟨fun i mi => carry _ (old.1 i mi),fun none => carry _ (old.2 none)⟩
  · have new_ : x∈(J).points := Or.resolve_left m member
    have blank := (ent.newRooms x (post.coord_of_point new_) (fun h => member (rep.coordinates.mp h))).2
    refine ⟨?_,fun _ => blank (field d g) (by cases d <;> cases g <;> decide)⟩
    intro i hit
    have pivot := log_support (row:=tag_) rows.edges hit
    exact False.elim (member (source_point pivot))

end DCH.Merger.Physical.PaperReplace
