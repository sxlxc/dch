module

public import DCH.Merger.Machine.ReplaceKeepTable

/-! Restrict the pivot neighbor cache, the two incident bridge slots, equality fields and the visible list to the live public rows. -/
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

structure Public (h k : Storage) (I : Inputs) (root l r : ℕ) (A B : List Cell) (es : List Item)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) : Prop where
  src : Sources h k root l r A B es
  slot : ∀q∈I.points,∀g,Keeps h k (room q g)
  master : Keeps h k dir
  event : ∀z∈I.eventSet,Keeps h k (addr z)

local notation "retain" => Public h k I root l r A B es room dir addr

theorem holds (deadRows : ∀i∈dead,saved i) :
    Public h (eraseAll h dead) I root l r A B es room dir addr := by
  exact ⟨sources fun _ m => erase_keeps h fun a => (deadRows _ a).reserved m,
    fun q m g => erase_keeps h fun a => (deadRows _ a).apart q m g rfl,
    erase_keeps h fun a => (deadRows _ a).dirOff rfl,
    fun z m => erase_keeps h fun a => (deadRows _ a).events z m rfl⟩

theorem in_body {g : Bool} {q : Cell} (m : q∈cells g A B) : q∈A++B := by
  cases g
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem body_point (rep : represented) {g : Bool} {q : Cell} (m : q∈cells g A B) : q.point∈I.points :=
  rep.coordinates.mp (List.mem_map_of_mem (f:=Cell.point) (in_body m))

theorem Public.arcs (kept : retain) (rep : represented) :
    atlas.Stored k (locate es) room := by
  refine ⟨?_,fun g c m => ((kept.src.body c (in_body m)).1.word 2).trans (rep.arcs.backlink g c m)⟩
  intro g c m
  have old := rep.arcs.slots g c m
  have pt := body_point rep m
  have stay := kept.slot c.point pt
  refine ⟨((kept.src.name rep _ pt).word 7).trans old.first,((stay true).word 3).trans old.second,
    fun s eq => ((stay s).word 0).trans (old.empty s eq),?_⟩
  intro s a eq
  have stored := old.used s a eq
  exact ⟨((stay s).word 0).trans stored.edit,((stay s).word 1).trans stored.keep,
    ((stay s).word 2).trans stored.target⟩

theorem Public.fields (kept : retain) (rep : represented)
    (cache : EqualityFields h room slots (fun g => cells g A B)) :
    EqualityFields k room slots (fun g => cells g A B) :=
  fun g q m z => ((kept.slot _ (body_point rep m) true).word _).trans (cache g q m z)

theorem Public.incoming (kept : retain) (rep : represented) : Incoming k I (locate es) := by
  intro p m
  obtain ⟨b,seen,eq⟩ := rep.incoming _ m
  exact ⟨b,((kept.src.visible rep _ m).word 5).trans seen,eq⟩

theorem Public.hidden (kept : retain) (rep : represented) : HiddenClear k I (locate es) :=
  fun q m off => ((kept.src.name rep _ m).word 5).trans (rep.hidden q m off)

theorem Public.shown (kept : retain) (rep : represented) :
    Doubly k (I.visible.map (locate es)) := by
  have stable (j) (m : j∈I.visible.map (locate es)) : Keeps h k j := by
    obtain ⟨q,v,rfl⟩ := List.mem_map.mp m
    exact kept.src.visible rep _ v
  exact ⟨links stable rep.shown.forward,links (fun _ m => stable _ (List.mem_reverse.mp m)) rep.shown.backward⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
