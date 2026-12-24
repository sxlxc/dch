module

public import DCH.Unified.Bootstrap.Functor.Span
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {m : Rows 12} {header stop last dest : ℕ} {slot r : Fin 12 → Word}
    {count : Word}

theorem write_dest (hd : header ≠ dest) (sd : stop ≠ dest) (ld : last ≠ dest) :
    (slotHeap m header stop last dest slot count).lookup dest = some slot := by
  rw [slotHeap, putField_other ld.symm, putField_other hd.symm, putField_other sd.symm,
    putField_other sd.symm, Finmap.lookup_insert]

theorem write_other {i : ℕ} (hd : i ≠ header) (sd : i ≠ stop) (ld : i ≠ last) (dd : i ≠ dest) :
    (slotHeap m header stop last dest slot count).lookup i = m.lookup i := by
  rw [slotHeap, putField_other ld, putField_other hd, putField_other sd,
    putField_other sd, Finmap.lookup_insert_of_ne _ dd]

theorem write_header (hs : header ≠ stop) (hl : header ≠ last) (hd : header ≠ dest)
    (rd : m.lookup header = some r) :
    (slotHeap m header stop last dest slot count).lookup header =
      some (Function.update r 3 (.ptr dest)) := by
  rw [slotHeap, putField_other hl]
  exact putField_read (by rw [putField_other hs, putField_other hs, Finmap.lookup_insert_of_ne _ hd, rd]) _ _

def bucketWrite (i stop last dest : ℕ) (count : Word) (r : Fin 12 → Word) :=
  let w := if i = stop then Function.update (Function.update r 0 (.ptr dest)) 1 count else r
  if i = last then Function.update w 2 (.ptr dest) else w

theorem write_bucket {i : ℕ} (out : i ≠ header) (nd : i ≠ dest) (rd : m.lookup i = some r) :
    (slotHeap m header stop last dest slot count).lookup i = some (bucketWrite i stop last dest count r) := by
  have saved : (m.insert dest slot).lookup i = some r := (Finmap.lookup_insert_of_ne _ nd).trans rd
  have before : (putField (putField (putField (m.insert dest slot) stop 0 (.ptr dest)) stop 1 count)
      header 3 (.ptr dest)).lookup i =
      some (if i = stop then Function.update (Function.update r 0 (.ptr dest)) 1 count else r) := by
    rw [putField_other out]
    split
    next e => subst i; exact putField_read (putField_read saved _ _) _ _
    next ne => rw [putField_other ne, putField_other ne, saved]
  unfold bucketWrite
  by_cases e : i = last
  · subst i; simp only [ite_true]; exact putField_read before _ _
  · rw [slotHeap, putField_other e, before]; simp [e]

theorem bucketWrite_two (i : ℕ) :
    bucketWrite i stop last dest count r 2 = if i = last then .ptr dest else r 2 := by
  unfold bucketWrite; split_ifs <;> simp

theorem bucketWrite_fields (i : ℕ) :
    bucketWrite i stop last dest count r 0 = (if i = stop then .ptr dest else r 0) ∧
    bucketWrite i stop last dest count r 1 = (if i = stop then count else r 1) ∧
    ∀ k : Fin 10, 3 ≤ k.val → bucketWrite i stop last dest count r (Fin.castAdd 2 k) = r (Fin.castAdd 2 k) := by
  unfold bucketWrite
  split_ifs <;> simp only [Function.update_of_ne (by decide : (0 : Fin 12) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 12) ≠ 2), Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 12) ≠ 1), true_and] <;>
    intro k h <;> fin_cases k <;> first | rfl | trivial

end DCH.Unified.Bootstrap.Functor
