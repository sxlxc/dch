module

public import DCH.Merger.Machine.ReplaceKeepSource

/-! Restrict the public source image to a heap with the same source cells. In particular a retained handle can still be dereferenced through its original base. -/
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
variable {idx : Seeds}

/-- Relinking the directory changes field zero of the root. The two
source headers need only the parent, first and last fields. -/
structure SourceFields (h k : Storage) (root l r : ℕ) (A B : List Cell) (es : List Item) : Prop where
  header : ∀i∈[root,l,r],∀f : Fin 9,f≠0 → read k i f=read h i f
  body : ∀q∈A++B,Keeps h k q.addr ∧ Keeps h k q.base
  handle : ∀e∈es,Keeps h k e.addr

private theorem header_thread {xs : List Cell}
    (entry : ∀ f : Fin 9,f≠0 → read k i f=read h i f)
    (held : ∀q∈xs,Keeps h k q.addr ∧ Keeps h k q.base)
    (prior : Thread h i xs) : Thread k i xs := by
  have rows (j) (m : j∈xs.map Cell.addr) : Keeps h k j := by
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp m
    exact (held q member).1
  exact ⟨⟨(entry _ (by decide)).trans prior.forward.1,links rows prior.forward.2⟩,
    ⟨(entry _ (by decide)).trans prior.backward.1,
      links (fun j m => rows j (List.mem_reverse.mp m)) prior.backward.2⟩,
    prior.unique,chain held prior.cells⟩

theorem SourceFields.ready (held : SourceFields h k root l r A B es) (tab : oldTable) : newTable := by
  have master := held.header root List.mem_cons_self
  have hdrs (g) : headers l r g ∈ [root,l,r] := by cases g <;> simp [headers]
  refine ⟨tab.legal,⟨tab.roots.current,(master 3 (by decide)).trans tab.roots.leftHeader,
    (master 4 (by decide)).trans tab.roots.rightHeader,
    header_thread (held.header l (by simp)) (fun q m => held.body q (List.mem_append_left _ m)) tab.roots.leftSource,
    header_thread (held.header r (by simp)) (fun q m => held.body q (List.mem_append_right _ m)) tab.roots.rightSource⟩,
    ⟨fun g => (master (SharedHandle.side g) (by cases g <;> decide)).trans (tab.directory.header g),
      fun g => (held.header _ (hdrs g) 2 (by decide)).trans (tab.directory.parent g)⟩,tab.left,tab.right,
    tab.shells,tab.handles,tab.points,tab.side,?_,tab.reserved,tab.separate,tab.privateHeaders⟩
  intro e he
  obtain ⟨⟨base,valid⟩,back,dir_,marked⟩ := tab.refs e he
  have keep := held.handle e he
  have source (g) (c) (eq : e.group.owners.atSide g=some c) :
      Keeps h k c.addr ∧ Keeps h k c.base := by
    have mem : c∈(if g then B else A) := by
      rw [←tab.side]
      exact List.mem_filterMap.mpr ⟨e,he,eq⟩
    apply held.body
    cases g
    · exact List.mem_append_left _ mem
    exact List.mem_append_right _ mem
  refine ⟨⟨base,⟨⟨(keep.word 0).trans valid.primary,
      fun g => (keep.word _).trans (valid.shell g)⟩,valid.owned,?_⟩⟩,
    fun g c eq => ((source g c eq).1.word 2).trans (back g c eq),
    (keep.word 8).trans dir_,(keep.word 2).trans marked⟩
  intro g c eq
  obtain ⟨point,first,row⟩ := valid.rows g c eq
  obtain ⟨a,b⟩ := source g c eq
  exact ⟨point,(a.word 0).trans first,payload b row⟩

theorem Sources.ready (held : Sources h k root l r A B es) (tab : oldTable) : newTable := by
  apply SourceFields.ready _ tab
  refine ⟨?_,held.body,held.handle⟩
  intro j m f _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact held.entry.word _
  · exact held.left.word _
  · exact held.right.word _

theorem Sources.name (held : Sources h k root l r A B es) (rep : represented) (p : Point)
    (m : p∈I.points) : Keeps h k (locate es p) := by
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨e,he,_,id⟩ := tab.item (rep.coordinates.mpr m)
  exact id ▸ held.handle e he

theorem Sources.visible (held : Sources h k root l r A B es) (rep : represented) (p : Point)
    (m : p∈I.visible) : Keeps h k (locate es p) :=
  held.name rep p (upperVertices_subset _ (mem_upperChain.mp m))

end Reclaim

end DCH.Merger.Physical.PaperReplace
