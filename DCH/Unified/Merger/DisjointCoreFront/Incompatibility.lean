module
public import DCH.Unified.Merger.DisjointCoreFront.Contacts
public import DCH.Unified.Merger.DisjointCoreFront.Obstruction
public import DCH.Unified.Merger.DisjointCoreFront.Fan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ}
  {r : ℕ} {h : Heap} {b : Bool}

theorem lane_nodup (g : Graph x r h) (b : Bool) : (x.lane b).Nodup := by
  have nd := (List.nodup_cons.mp g.unique).2
  have first := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  have all : x.all.Nodup := List.Nodup.of_map Loc.node (List.nodup_append.mp first).2.1
  cases b
  · exact (List.nodup_append.mp all).1
  exact (List.nodup_append.mp all).2.1

def incomingSlots (x : Data) (b : Bool) (j : ℕ) :=
  ((Finset.range (x.lane b).length) ×ˢ (Finset.univ : Finset Bool)).filter
    fun z => x.jump b z.1 z.2 = some j

theorem incoming_bound (g : Graph x r h) (l : Logical x I H u) (b : Bool) (j : ℕ) :
    (incomingSlots x b j).card ≤ 2 := by
  have inj : Set.InjOn Prod.snd (↑(incomingSlots x b j) : Set (ℕ × Bool)) := by
    rintro ⟨i,d⟩ a ⟨k,e⟩ c eq
    change d = e at eq
    subst e
    exact Prod.ext (incoming_unique l (Finset.mem_filter.mp a).2
      (Finset.mem_filter.mp c).2 (lane_nodup g b)) rfl
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_univ _).trans (by decide)

/-- The previous obstruction cannot occur even on the shortest padded lane. -/
theorem fan_excluded (g : Graph x r h) (l : Logical x I H u) (k : ℕ) :
    x.jump b ≠ fan k := by
  intro eq
  have one {i j : ℕ} {d : Bool} (a : x.jump b i d = some k) (c : x.jump b j d = some k) :=
    incoming_unique l a c (lane_nodup g b)
  by_cases small : k < 2
  · have := one (i:=2) (j:=3) (d:=false) (by simp [eq,fan,small])
      (by simp [eq,fan,show k < 3 by omega])
    contradiction
  have := one (i:=0) (j:=1) (d:=true) (by simp [eq,fan,show 0 < k by omega])
    (by simp [eq,fan,show 1 < k by omega])
  contradiction

end DCH.Unified.Merger.DisjointCoreFront
