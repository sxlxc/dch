module

public import DCH.IntervalTree.EndpointMaintenance
import Mathlib.Tactic

/-! Split evacuation preserves the half-settled density test at every
address. No traversal of unaffected heaps is used to restore density. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry
open Incidence Finset

def occupants (f : Fields) (u : ℕ) := (enumerate f u).ret.toFinset

theorem occupants_ok {f : Fields} {book} (r : Rep f book) (u : ℕ) :
    (occupants f u).card=f.count u ∧ ∀ i, i ∈ occupants f u ↔ f.owner i=some u := by
  simp only [occupants,(enumerate_ok r u).1,List.mem_toFinset,List.toFinset_card_of_nodup (r.unique u),←r.size,←r.owns,and_self_iff,implies_true]

def fixed (s : State) (u : ℕ) := (occupants s.actual u).filter (fun i => s.canonical.owner i=some u)
def extra (s : State) (u : ℕ) := occupants s.actual u \ fixed s u

theorem populations {s : State} (ok : s.Valid) (u : ℕ) :
    (occupants s.actual u).card=s.actual.count u ∧ (fixed s u).card=s.settled.count u ∧
    (∀ i, i ∈ extra s u ↔ s.actual.owner i=some u ∧ s.canonical.owner i≠some u) ∧
    (∀ i, i ∈ fixed s u ↔ s.actual.owner i=some u ∧ s.canonical.owner i=some u) ∧
    (extra s u).card+(fixed s u).card=(occupants s.actual u).card := by
  obtain ⟨⟨a,va⟩,_,⟨z,vz⟩,matchup⟩ := ok
  have left := occupants_ok va u
  have right := occupants_ok vz u
  have exactSet : fixed s u=occupants s.settled u := by
    ext i; simp only [fixed,mem_filter,left.2,right.2,matchup,agree]
    split_ifs <;> grind
  exact ⟨left.1,exactSet ▸ right.1,fun i => by simp [extra,fixed,left.2]; tauto,fun i => by simp [fixed,left.2],
    card_sdiff_add_card_eq_card (filter_subset _ _)⟩

theorem dense_iff {s : State} (ok : s.Valid) (u : ℕ) :
    ¬s.dirty u ↔ (extra s u).card ≤ (fixed s u).card := by
  have ⟨a,b,_,_,n⟩ := populations ok u; unfold State.dirty; omega

end DCH.IntervalTree.Registry

namespace DCH.IntervalTree.BucketMemory
open Parametric BTree.Addressed Registry
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

theorem split_density (hp : VerticalHeap H D) (point : ℕ → Point) (b : Bounds) (s : State H) (vs : Valid hp point s)
    (e : Event) (u : ℕ) (dense : ¬s.links.dirty u) : ¬(split hp point b s e).ret.links.dirty u := by
  let t := (split hp point b s e).ret
  have ⟨valid,homes,owners,_⟩ := split_ok hp point b s vs e
  have m := populations vs.1 u
  have n := populations valid.1 u
  apply (dense_iff valid.1 u).mpr
  by_cases top : u=e.old
  · subst u
    have eq : extra t.links e.old=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i inside
      obtain ⟨here,away⟩ := (n.2.2.1 i).mp inside
      rw [owners] at here
      by_cases hit : s.links.actual.owner i=some e.old
      · exact away ((congrFun homes i).trans (by simpa [hit] using here))
      · simp [hit] at here
    change (extra t.links e.old).card ≤ _; simp [eq]
  · have shrink : extra t.links u ⊆ extra s.links u := by
      intro i inside
      obtain ⟨atU,away⟩ := (n.2.2.1 i).mp inside
      rw [owners] at atU
      by_cases hit : s.links.actual.owner i=some e.old
      · exact (away ((congrFun homes i).trans (by simpa [hit] using atU))).elim
      · have old : s.links.actual.owner i=some u := by simpa [hit] using atU
        apply (m.2.2.1 i).mpr ⟨old,?_⟩
        intro held; apply away; rw [homes]; simp [moveHome,held,Event.apply,top]
    have grow : fixed s.links u ⊆ fixed t.links u := by
      intro i inside
      obtain ⟨old,held⟩ := (m.2.2.2.1 i).mp inside
      apply (n.2.2.2.1 i).mpr
      rw [owners,homes]; simp [old,held,top,moveHome,Event.apply]
    exact (Finset.card_le_card shrink).trans (((dense_iff vs.1 u).mp dense).trans (Finset.card_le_card grow))

theorem splits_density (hp : VerticalHeap H D) (point : ℕ → Point) (b : Bounds) (s : State H) (vs : Valid hp point s)
    (es : List Event) (u : ℕ) (dense : ¬s.links.dirty u) : ¬(splits hp point b s es).ret.links.dirty u := by
  induction es with
  | nil => exact dense
  | cons e es ih => exact split_density hp point b _ (splits_ok hp point b s vs es).1 e u ih

end DCH.IntervalTree.BucketMemory
