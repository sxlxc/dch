module

public import DCH.Merger.Machine.ReplaceKeepPublic

/-! The private rows needed by a closed certificate. The two directional owner cells, site rows, selected guards and facing descriptors are included. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Reclaim
variable {h k : Storage} {dead : List ℕ} {i j : ℕ}
  {root l r dir : ℕ} {A B : List Cell} {es : List Item} {room : Point→Bool→ℕ}
  {addr : Tagged→ℕ} {old : Ray→Option RayRow} {atlas : Atlas I (fun g => cells g A B)}
  {reg : Fin 10→Word}
local notation "sourceRows" => footprint root l r A B es
local notation "represented" => BridgeImage h I root l r A B es room dir addr old atlas
local notation "saved" id:max => ArchiveRow h I (footprint root l r A B es) room dir addr id

local notation "oldTable" => SharedHandle.Creation.Ready (Memory.mk reg h) I root l r A B es
local notation "newTable" => SharedHandle.Creation.Ready (Memory.mk reg k) I root l r A B es
variable {slots : Bool→Point→Bool→Option ℕ}

local notation "retain" => Public h k I root l r A B es room dir addr

variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {whole : Sites table a b}
  {selected : Point→ℕ} {start : ℕ} {rows : List SiteRow} {owners : Point→OwnerPair} {faces : Point→EndRow}

local notation "registry" mem:max => ArchiveRows mem I d root l r A B es room dir addr G start rows selected owners faces
local notation "rooms" => (fun q => room q true) '' (SetLike.coe (Inputs.points I))
local notation "guide" => guardOf d selected owners
local notation "marked" mem:max => MarkedSites mem faces (publicEvent owners) guide whole start rows rooms I.points
  (locate es) (fun q => room q true) d

structure Private (h k : Storage) (I : Inputs) (d : Bool) (start : ℕ) (rows : List SiteRow)
    (selected : Point→ℕ) (owners : Point→OwnerPair) (faces : Point→EndRow) : Prop where
  header : Keeps h k start
  site : ∀z∈rows,Keeps h k z.addr
  guard : ∀key,registered I d key → ∀g,Keeps h k (guardOf g selected owners key)
  face : ∀q,finiteTag q∈finiteTags I → Keeps h k (faces q).addr

local notation "privateRows" => Private h k I d start rows selected owners faces

theorem Keeps.private_ (e : Keeps h k i) (safe : saved i) :
    ArchiveRow k I sourceRows room dir addr i :=
  ⟨e.live safe.live,safe.reserved,safe.apart,safe.dirOff,safe.events⟩

theorem Keeps.endRow {v : EndRow} (e : Keeps h k v.addr) (stored : v.Stored h) : v.Stored k :=
  ⟨e.column stored.column,fun g => (e.word _).trans (stored.shells g)⟩

theorem same_tag {z} (m : z∈finiteTags I) : finiteTag z.point=z := by
  obtain ⟨_,rfl⟩ := show ∃p,z=finiteTag p from by
    have tag := (Finset.mem_filter.mp m).2
    cases z
    simp_all [finiteTag]
  rfl

theorem Private.register (hold : privateRows) (reg : registry h) (kept : retain) : registry k := by
  have pair (z) (m : z∈finiteTags I) (g) : Keeps h k ((owners z.point).cell g) :=
    hold.guard (.inr z.point) (show finiteTag z.point∈finiteTags I by rw [same_tag m];exact m) g
  refine ⟨hold.header.private_ reg.header,fun z m => (hold.site z m).private_ (reg.sites z m),
    reg.located,?_,fun z m g => (pair z m g).private_ (reg.pair z m g),
    fun t m => (hold.guard t m d).private_ (reg.cells t m),
    fun t m => ((hold.guard t m d).word 0).trans (reg.idle t m),
    reg.separate,reg.unique,reg.cols,reg.edges,
    fun q m => (hold.face q m).endRow (reg.stored q m),
    fun q m => (hold.face q m).private_ (reg.privacy q m),reg.shells⟩
  intro z m
  have act := reg.active z m
  have pub : Keeps h k (owners z.point).publicId := by
    rw [reg.located z m]
    exact kept.event _ (Finset.mem_filter.mp m).1
  exact ⟨⟨(pub.word 8).trans act.stored.root,((pair z m false).word 3).trans act.stored.second,
    (pair z m true).live act.stored.live,act.stored.distinct⟩,
    fun g => ((pair z m g).word 0).trans (act.clear g)⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
