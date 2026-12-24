module

public import DCH.Hull.ChartSlotFootprint
import Mathlib.Tactic

/-! Recover the precise three records required by the existing
Join--Delete singleton from the six physically allocated chart rows.
Every old record keeps the same address and contents. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open scoped Classical

variable {m k : Rows 6} {H K : Rows 9} {mate : ℕ → ℕ} {p : Point} {name : Name}

structure Grown (H K : Rows 9) (mate next : ℕ → ℕ) (m k : Rows 6) : Prop where
  data : Packed K k next
  extends_ : Extends H K
  names : ∀i∈H.keys,next i=mate i
  keep : ∀i∈m,k.lookup i=m.lookup i
  cells : k.keys.card=m.keys.card+6

theorem Raw.pack (raw : Raw k name p) (prev : Packed H m mate)
    (keep : ∀i∈m,k.lookup i=m.lookup i)
    (cells : k.keys.card=m.keys.card+6)
    (fresh : ∀d∈places,name d∉m)
    (unique : Set.InjOn name {d | d∈places}) :
    ∃K next,Grown H K mate next m k ∧
      Singleton.Ready K (name 2) (name 3) (name 4) p := by
  let root := Singleton.rootRecord (name 4)
  let base := Singleton.baseRecord p (name 2) (name 3) (name 4)
  let slot := Singleton.slotRecord (name 2) (name 3)
  let hr := H.insert (name 2) root
  let hb := hr.insert (name 3) base
  let hs := hb.insert (name 4) slot
  let mr := Function.update mate (name 2) (name 6)
  let mb := Function.update mr (name 3) (name 7)
  let ms := Function.update mb (name 4) (name 9)
  have diff {a b} (ha : a∈places) (hb : b∈places) (ne : a≠b) :
      name a≠name b := fun eq => ne (unique ha hb eq)
  have free (a) (ha : a∈places) : Outside H mate (name a) := prev.outside (fresh a ha)
  have r := free 2 (by decide)
  have cut (a) (ha : a∈places) (x : a≠2) (y : 6≠a) : Outside hr mr (name a) :=
    (free a ha).add (diff ha (by decide) x) (diff (by decide) ha y) _
  have b := cut 3 (by decide) (by decide) (by decide)
  have last (a) (ha : a∈places) (x : a≠2) (y : 6≠a) (z : a≠3) (w : 7≠a) :
      Outside hb mb (name a) :=
    (cut a ha x y).add (diff ha (by decide) z) (diff (by decide) ha w) _
  have o := last 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have start : Packed hr k mr := (prev.move keep).insert r (free 6 (by decide))
    (diff (by decide) (by decide) (by decide)) raw.root
  have mid : Packed hb k mb := start.insert b (cut 7 (by decide) (by decide) (by decide))
    (diff (by decide) (by decide) (by decide)) raw.base
  have ready : Packed hs k ms :=
    mid.insert o (last 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (diff (by decide) (by decide) (by decide)) raw.occurrence
  have rb : name 2≠name 3 := diff (by decide) (by decide) (by decide)
  have rs : name 2≠name 4 := diff (by decide) (by decide) (by decide)
  have bs : name 3≠name 4 := diff (by decide) (by decide) (by decide)
  refine ⟨hs,ms,⟨ready,?_,?_,keep,cells⟩,by simp [rb,rs,bs],?_,?_,Finmap.lookup_insert _⟩
  · intro i row rd
    exact extends_insert o slot i row (extends_insert b base i row (extends_insert r root i row rd))
  · intro i hi
    have ne (a) (ha : a∈places) : i≠name a :=
      fun eq => (free a ha).1 (eq ▸ hi)
    unfold ms mb mr
    rw [Function.update_of_ne (ne 4 (by decide)),Function.update_of_ne (ne 3 (by decide)),
      Function.update_of_ne (ne 2 (by decide))]
  · exact (Finmap.lookup_insert_of_ne _ rs).trans
      ((Finmap.lookup_insert_of_ne _ rb).trans (Finmap.lookup_insert _))
  · exact (Finmap.lookup_insert_of_ne _ bs).trans (Finmap.lookup_insert _)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
