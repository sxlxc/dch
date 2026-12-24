module

public import DCH.Merger.Machine.ReplaceStep

/-! Private releases leave source payloads, both source threads and the public handle directory untouched. -/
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

def Keeps (h k : Storage) (i : ℕ) := k.lookup i=h.lookup i

theorem Keeps.word (eq : Keeps h k i) (f : Fin F) : read k i f=read h i f := by
  unfold FingerTree.Code.read
  rw [show k.lookup i=h.lookup i from eq]

theorem Keeps.live (eq : Keeps h k i) (mem : i∈h.keys) : i∈k.keys := by
  rw [Finmap.mem_keys,←Finmap.lookup_isSome,show k.lookup i=h.lookup i from eq,
    Finmap.lookup_isSome,←Finmap.mem_keys]
  exact mem

theorem erase_keeps (h : Storage) (unused : i∉dead) : Keeps h (eraseAll h dead) i :=
  (eraseAll_lookup h dead i).trans (ite_eq_right unused)

theorem links {xs : List ℕ} {f : Fin F} {last : Word}
    (held : ∀i∈xs,Keeps h k i) (prior : Links h f xs last) : Links k f xs last := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨((held _ List.mem_cons_self).word f).trans prior.1,ih (fun i m => held i (.tail _ m)) prior.2⟩

theorem payload {q : Cell} (held : Keeps h k q.base) (base : Base h q) : Base k q := by
  obtain ⟨a,eq,x,y⟩ := base
  exact ⟨a,Eq.trans held eq,x,y⟩

theorem chain {xs : List Cell} {f : Fin F}
    (held : ∀q∈xs,Keeps h k q.addr ∧ Keeps h k q.base)
    (prior : Chain h f xs) : Chain k f xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨a,eq,b,x,base,tail⟩ := prior
    obtain ⟨left,right⟩ := held q List.mem_cons_self
    exact ⟨a,Eq.trans left eq,b,x,payload right base,ih (fun _ m => held _ (.tail _ m)) tail⟩

theorem thread {xs : List Cell} (header : Keeps h k i)
    (held : ∀q∈xs,Keeps h k q.addr ∧ Keeps h k q.base)
    (prior : Thread h i xs) : Thread k i xs := by
  have rows (j) (m : j∈xs.map Cell.addr) : Keeps h k j := by
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp m
    exact (held q member).1
  refine ⟨links ?_ prior.forward,links ?_ prior.backward,prior.unique,chain held prior.cells⟩
  · intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact header
    exact rows j m
  · intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact header
    exact rows j (List.mem_reverse.mp m)

structure Sources (h k : Storage) (root l r : ℕ) (A B : List Cell) (es : List Item) : Prop where
  entry : Keeps h k root
  left : Keeps h k l
  right : Keeps h k r
  body : ∀q∈A++B,Keeps h k q.addr ∧ Keeps h k q.base
  handle : ∀e∈es,Keeps h k e.addr

theorem sources (held : ∀i∈sourceRows,Keeps h k i) : Sources h k root l r A B es := by
  simp only [footprint,List.mem_cons,List.mem_append,List.mem_map] at held
  exact ⟨held _ (.inl rfl),held _ (.inr (.inl rfl)),held _ (.inr (.inr (.inl rfl))),
    fun q m => ⟨held _ (.inr (.inr (.inr (.inl (.inl ⟨q,List.mem_append.mp m,rfl⟩))))),
      held _ (.inr (.inr (.inr (.inl (.inr ⟨q,List.mem_append.mp m,rfl⟩)))))⟩,
    fun e m => held _ (.inr (.inr (.inr (.inr ⟨e,m,rfl⟩))))⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
