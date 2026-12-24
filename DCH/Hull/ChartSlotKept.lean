module

public import DCH.Hull.ChartSlotAccess
import Mathlib.Tactic

/-! Physical release links are outside the nine logical fields.
Metadata rows on the same spine lie outside all logical pairs. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame
open scoped Classical

variable {H K J : Rows 9} {m k w : Rows 6} {mate next last_ : ℕ → ℕ}

structure Kept (H : Rows 9) (m : Rows 6) (mate : ℕ → ℕ)
    (K : Rows 9) (k : Rows 6) (next : ℕ → ℕ) : Prop where
  link : ∀i row,m.lookup i=some row → ∃v,k.lookup i=some v ∧ v 5=row 5
  spare : ∀i∈m,Outside H mate i → k.lookup i=m.lookup i ∧ Outside K next i

theorem Kept.refl (H : Rows 9) (m : Rows 6) (mate : ℕ → ℕ) :
    Kept H m mate H m mate :=
  ⟨fun _ row rd => ⟨row,rd,rfl⟩,fun _ _ off => ⟨rfl,off⟩⟩

theorem Kept.trans (a : Kept H m mate K k next) (b : Kept K k next J w last_) :
    Kept H m mate J w last_ := by
  constructor
  · intro i row rd
    obtain ⟨v,hit,x⟩ := a.link _ _ rd
    obtain ⟨z,found,y⟩ := b.link _ _ hit
    exact ⟨_,found,y.trans x⟩
  · intro i hi off
    obtain ⟨same,other⟩ := a.spare _ hi off
    have mem : i∈k := Finmap.mem_iff.mpr (same.symm ▸ Finmap.mem_iff.mp hi)
    obtain ⟨eq,out⟩ := b.spare _ mem other
    exact ⟨eq.trans same,out⟩

theorem Kept.write {i : ℕ} {v : Primary.Record} (live : i∈H)
    (edit : Blocks.Rewrite m k [i,mate i]) :
    Kept H m mate (H.insert i v) k mate := by
  constructor
  · intro a row rd
    exact edit.release _ _ rd
  · intro a _ off
    have miss : a≠i := fun eq => off.1 (eq.symm ▸ live)
    refine ⟨edit.outside _ (by simp [miss,Ne.symm (off.2 i live)]),?_,?_⟩
    · intro hit;exact off.1 ((Finmap.mem_insert.mp hit).resolve_left miss)
    · intro j hj
      exact off.2 _ ((Finmap.mem_insert.mp hj).elim (fun eq => eq.symm ▸ live) id)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
