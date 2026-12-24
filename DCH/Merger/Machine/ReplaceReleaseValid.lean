module

public import DCH.Merger.Machine.ReplaceKeepSites

/-! A reusable condition for releasing rows after publishing the repaired certificate. It checks only public separation, the current site list and the registered private records. -/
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

local notation "privateRows" => Private h k I d start rows selected owners faces

structure Off (I : Inputs) (d : Bool) (start : ℕ) (rows : List SiteRow)
    (selected : Point→ℕ) (owners : Point→OwnerPair) (faces : Point→EndRow) (i : ℕ) : Prop where
  sites : i∉start::rows.map SiteRow.addr
  guard : ∀key,registered I d key → ∀g,i≠guardOf g selected owners key
  face : ∀q,finiteTag q∈finiteTags I → i≠(faces q).addr

theorem free_private (h : Storage) (miss : ∀i∈dead,Off I d start rows selected owners faces i) :
    Private h (eraseAll h dead) I d start rows selected owners faces :=
  ⟨erase_keeps h fun m => (miss _ m).sites List.mem_cons_self,
    fun _ mz => erase_keeps h fun m => (miss _ m).sites (.tail _ (List.mem_map_of_mem mz)),
    fun key live g => erase_keeps h fun m => (miss _ m).guard key live g rfl,
    fun q live => erase_keeps h fun m => (miss _ m).face q live rfl⟩

variable {X : Finset Point} {f : Cabinet I d X}

def Retirable (f : Cabinet I d X) (i : ℕ) :=
  ArchiveRow f.image.heap I (footprint f.image.root f.image.l f.image.r f.image.A f.image.B f.image.es)
    f.image.room f.image.dir f.image.addr i ∧
    Off I d f.start f.arc.rows f.selected f.arc.owners f.arc.faces i

def release (f : Cabinet I d X) (ids : List ℕ) : Cabinet I d X :=
  {f with image:={f.image with heap:=eraseAll f.image.heap ids}}

theorem release_valid (ok : f.Valid) (gp : GeneralPosition I.points) (ex : exclusive I)
    (may : ∀i∈dead,Retirable f i) : (release f dead).Valid := by
  have src := ok.source
  subst X
  have scene := ok.shelled.stationed
  have orig := scene.ported
  have base := orig.tapes.base
  have rep := base.main
  have live := rep.housed
  have kept := holds (fun _ m => (may _ m).1)
  have hold := free_private f.image.heap (fun _ m => (may _ m).2)
  have hit : Recorded I f.arc.forward := recorded ok.legal gp ex live.cuts live.inner
  have house : Housed (release f dead).image d f.arc.forward f.start f.arc.rows
      f.selected f.arc.owners f.arc.faces :=
    ⟨live.source,kept.bridge live.links gp ex,kept.fields live.links live.eqs,
      hold.register live.registry kept,live.placement,hold.marked_sites live.registry kept live.links hit live.marked,
      live.inner,live.cuts⟩
  have main : f.arc.Rep (d:=d) (release f dead).image f.start f.selected :=
    ⟨house,rep.active,rep.apart,rep.index,rep.links,rep.spaced⟩
  have both : f.arc.PairedRep (d:=d) f.store (release f dead).image f.start f.selected :=
    ⟨main,base.back,base.localCut,base.reverse,base.crossings,base.accounted⟩
  exact ⟨⟨⟨⟨⟨both,orig.tapes.forward,orig.tapes.reverse⟩,orig.source,orig.index⟩,scene.seeds,scene.line⟩,
    ok.shelled.index⟩,ok.exits,ok.pins⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
