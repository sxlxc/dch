module

public import DCH.Hull.ChartSlotLeaf
import Mathlib.Tactic

/-! A new pair has two fresh addresses in the surrounding chart.
Extending the packed subheap keeps all old addresses, including the
private second rows which contain the backward links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame
open Merger.Physical (Extends)
open scoped Classical

variable {m k : Rows 6} {H K : Rows 9} {mate : ℕ → ℕ} {a b i : ℕ} {v : Record}

def Outside (H : Rows 9) (mate : ℕ → ℕ) (i : ℕ) :=
  i∉H ∧ ∀j∈H.keys,mate j≠i

theorem Packed.outside (ok : Packed H m mate) (absent : i∉m) :
    Outside H mate i := by
  constructor
  · intro mem
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
    exact absent (ok.at_ _ _ rd).low.live
  · intro j hj eq
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hj
    exact absent (eq ▸ (ok.at_ _ _ rd).high.live)

theorem Outside.add (old : Outside H mate i) (lo : i≠a) (hi : b≠i) (v : Record) :
    Outside (H.insert a v) (Function.update mate a b) i := by
  refine ⟨fun mem => (Finmap.mem_insert.mp mem).elim lo old.1,?_⟩
  intro j mem
  by_cases same : j=a
  · subst j
    rw [Function.update_self];exact hi
  rw [Function.update_of_ne same]
  exact old.2 _ ((Finmap.mem_insert.mp mem).resolve_left same)

theorem Packed.insert (ok : Packed H m mate) (lo : Outside H mate a) (hi : Outside H mate b)
    (ne : b≠a) (pair : Pair m a b v) :
    Packed (H.insert a v) m (Function.update mate a b) := by
  constructor
  · intro j mem
    by_cases same : j=a
    · subst j
      rw [Function.update_self]
      exact fun bad => (Finmap.mem_insert.mp bad).elim ne hi.1
    have held := (Finmap.mem_insert.mp mem).resolve_left same
    rw [Function.update_of_ne same]
    exact fun bad => (Finmap.mem_insert.mp bad).elim (lo.2 _ held) (ok.apart _ held)
  · intro j hj l hl eq
    by_cases left : j=a
    · subst j
      by_cases right : l=a
      · exact right.symm
      rw [Function.update_self,Function.update_of_ne right] at eq
      exact (hi.2 _ ((Finmap.mem_insert.mp hl).resolve_left right) eq.symm).elim
    by_cases right : l=a
    · subst l
      rw [Function.update_of_ne left,Function.update_self] at eq
      exact (hi.2 _ ((Finmap.mem_insert.mp hj).resolve_left left) eq).elim
    rw [Function.update_of_ne left,Function.update_of_ne right] at eq
    exact ok.unique ((Finmap.mem_insert.mp hj).resolve_left left)
      ((Finmap.mem_insert.mp hl).resolve_left right) eq
  · intro j r rd
    by_cases same : j=a
    · subst j
      rw [Finmap.lookup_insert] at rd
      cases Option.some.inj rd
      rw [Function.update_self];exact pair
    rw [Finmap.lookup_insert_of_ne _ same] at rd
    rw [Function.update_of_ne same];exact ok.at_ _ _ rd

theorem Packed.empty (m : Rows 6) : Packed ∅ m (fun _ => 0) := by
  constructor <;> simp [Set.InjOn]

theorem extends_insert (lo : Outside H mate a) (v : Record) :
    Extends H (H.insert a v) :=
  fun i _ rd => (Finmap.lookup_insert_of_ne _ (fun e : i=a =>
    lo.1 (e ▸ Finmap.mem_of_lookup_eq_some rd))).trans rd

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
