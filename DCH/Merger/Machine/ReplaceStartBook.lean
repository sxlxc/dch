module

public import DCH.Merger.Machine.ReplaceStartFixed

/-! The two guard populations are disjoint. Even when the orientation
changes, equality guards at two different crossings have different
addresses. The full directory can therefore be stamped in one pass. -/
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



namespace Startup

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

variable {fs : List (Point × ℕ)} {xs : List Cell}

structure Book (u : Layout) (I : Inputs) (d : Bool) (dir : ℕ) (addr : Tagged→ℕ)
    (h : Storage) (rs : List Record) (fs : List (Point × ℕ)) : Prop where
  active : Active u I d dir addr h rs
  choice : Choices I d fs
  fresh : ∀i∈fs.map Prod.snd,ArchiveRow h I u.owned u.room dir addr i
  idle : ∀i∈fs.map Prod.snd,read h i 0=some .nil
  off : (fs.map Prod.snd).Disjoint (privateRows rs)

local notation "book_" => Book u I d dir addr h rs fs
local notation "key_" g:max y:max => guardOf g (selected fs) (ownerMap rs) y
local notation "side_" => List.toFinset (Inputs.side I (!d))
variable {y z' : SiteKey} {f : Bool}

theorem Active.book (a : Active u I d dir addr h rs) (t : Fixed h k (u.source (!d)) fs) :
    Book u I d dir addr k rs fs :=
  ⟨a.extend t.al,t.chosen a.anchor,fun _ m => a.anchor.new t.al m,t.idle,
    fun _ m n => separate_nodes t.al _ m (a.private_ _ n).live⟩

theorem Book.choice_id (a : book_) (m : q∈side_) : selected fs q∈fs.map Prod.snd :=
  List.mem_map_of_mem (a.choice.present m)

theorem Book.guard_id (a : book_) (m : finiteTag q∈finiteTags I) (g : Bool) :
    (ownerMap rs q).cell g∈privateRows rs := by
  obtain ⟨r,mr,rfl⟩ := a.active.data.find m
  rw [a.active.data.pair mr]
  exact (rows_of mr).2 g

theorem Book.guard (a : book_) (m : registered I d y) (g : Bool) :
    row_ (key_ g y) ∧ read h (key_ g y) 0=some .nil := by
  cases y with
  | inl p => exact ⟨a.fresh _ (a.choice_id m),a.idle _ (a.choice_id m)⟩
  | inr p =>
    have ready := a.active.available (z:=finiteTag p) m
    exact ⟨ready.2 g,ready.1.clear g⟩

theorem Record.owner_mem (r : Record) (g : Bool) : r.owner.cell g∈r.privateRows := by
  cases g <;> simp [Record.privateRows,Record.owner,OwnerPair.cell]

theorem Book.unique (a : book_) (m : registered I d y) (n : registered I d z')
    (eq : key_ g y=key_ f z') : y=z' := by
  cases y with
  | inl x =>
    cases z' with
    | inl z => exact congrArg Sum.inl (a.choice.unique m n eq)
    | inr z =>
      change selected fs x=(ownerMap rs z).cell f at eq
      exact (a.off (a.choice_id m) (eq ▸ a.guard_id n f)).elim
  | inr x =>
    cases z' with
    | inl z =>
      change (ownerMap rs x).cell g=selected fs z at eq
      exact (a.off (a.choice_id n) (eq ▸ a.guard_id m g)).elim
    | inr z =>
      obtain ⟨r,mr,rfl⟩ := a.active.data.find (q:=x) m
      obtain ⟨w,mw,rfl⟩ := a.active.data.find (q:=z) n
      rw [guardOf,guardOf,a.active.data.pair mr,a.active.data.pair mw] at eq
      have same := separated a.active.distinct mr mw (r.owner_mem g) (eq ▸ w.owner_mem f)
      rw [same]

theorem Book.carry (a : book_) (after : Active u I d dir addr k rs)
    (c : Carry u I dir addr h k) : Book u I d dir addr k rs fs :=
  ⟨after,a.choice,fun _ m => c.row (a.fresh _ m),
    fun _ m => (c.record _ (a.fresh _ m) 0 (by decide)).trans (a.idle _ m),a.off⟩

theorem Book.extend (a : book_) (al : Allocated h k ids) : Book u I d dir addr k rs fs :=
  a.carry (a.active.extend al) (Carry.allocation a.active.anchor al)

theorem Book.stamp (a : book_) {xs : Stamps} (w : EqualityIndex.Stamped h k xs)
    (fresh : ∀i∈xs.map Prod.snd,row_ i) : Book u I d dir addr k rs fs :=
  a.carry (a.active.stamp w fresh) (Carry.stamp w fresh)

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
