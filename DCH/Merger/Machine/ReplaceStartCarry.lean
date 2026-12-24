module

public import DCH.Merger.Machine.ReplaceStartRegistry

/-! The guards need only fields zero and three of private rows and
the root word on the public crossing. This frame will also allow site
directory stamps to change private field eight. -/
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

structure Carry (u : Layout) (I : Inputs) (dir : ℕ) (addr : Tagged→ℕ) (h k : Storage) : Prop where
  old : h.keys⊆k.keys
  root : ∀z∈I.eventSet,read k (addr z) 8=read h (addr z) 8
  record : ∀i,ArchiveRow h I u.owned u.room dir addr i → ∀f : Fin 9,
    f≠8 → read k i f=read h i f

theorem Carry.allocation (a : base_) (grow : Allocated h k ids) : Carry u I dir addr h k :=
  ⟨fun _ m => base_live grow m,fun _ m => (retained grow (a.event m).1).word 8,
    fun _ p f _ => (retained grow p.live).word f⟩

theorem Carry.stamp {xs : Stamps} (w : EqualityIndex.Stamped h k xs)
    (fresh : ∀i∈xs.map Prod.snd,row_ i) : Carry u I dir addr h k :=
  ⟨w.1 ▸ Finset.Subset.refl _,
    fun _ m => w.2.2 _ _ (.inl (fun hit => (fresh _ hit).events _ m rfl)),
    fun _ _ _ ne => w.2.2 _ _ (.inr ne)⟩

theorem Carry.row (c : Carry u I dir addr h k) (p : row_ i) :
    ArchiveRow k I u.owned u.room dir addr i := preserved p (c.old p.live)

theorem Carry.face (c : Carry u I dir addr h k) {e : EndRow} (f : row_ e.addr) (st : e.Stored h) :
    e.Stored k := by
  obtain ⟨n,pos,l,r⟩ := st.column
  exact ⟨⟨n,pos,(c.record _ f 0 (by decide)).trans l,(c.record _ f 7 (by decide)).trans r⟩,
    fun g => (c.record _ f _ (by cases g <;> decide)).trans (st.shells g)⟩

theorem Active.carry (a : Active u I d dir addr h rs) (after : Anchor u I dir addr k)
    (free : u.Clear k) (c : Carry u I dir addr h k) :
    Active u I d dir addr k rs := by
  refine ⟨after,free,a.data,fun i m => c.row (a.private_ i m),a.distinct,?_,?_⟩
  · intro r mr
    obtain ⟨p,clear⟩ := a.pairs r mr
    have priv (g) := a.private_ _ ((rows_of mr).2 g)
    have public_ := c.root _ (a.data.issued mr)
    rw [←a.data.address r mr] at public_
    exact ⟨⟨public_.trans p.root,(c.record _ (priv false) 3 (by decide)).trans p.second,
      c.old p.live,p.distinct⟩,fun g => (c.record _ (priv g) 0 (by decide)).trans (clear g)⟩
  · intro r mr
    exact c.face (a.private_ _ (rows_of mr).1) (a.faces _ mr)

theorem Active.extend (a : Active u I d dir addr h rs) (al : Allocated h k ids) :
    Active u I d dir addr k rs :=
  a.carry (a.anchor.extend al) (clear_alloc a.blank al) (Carry.allocation a.anchor al)

theorem Active.stamp (a : Active u I d dir addr h rs) {xs : Stamps}
    (w : EqualityIndex.Stamped h k xs) (fresh : ∀i∈xs.map Prod.snd,row_ i) :
    Active u I d dir addr k rs := by
  have off : Outside u I dir xs :=
    fun _ m => ⟨(fresh _ m).reserved,(fresh _ m).dirOff,(fresh _ m).apart⟩
  obtain ⟨anchored,clear⟩ := a.anchor.stamp w off
  exact a.carry anchored (clear a.blank) (Carry.stamp w fresh)

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
