module

public import DCH.IntervalTree.TransactionBudget
import Mathlib.Tactic

/-! Removing a user-deleted ticket after its last catalog publication.
The line can still occupy a secondary heap as a superfluous entry;
its physical removal incurs one hypothetical deletion. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Kinetic BucketMemory Set
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem discard_work {j A} (hj : 256≤j) (mono : Monotone D) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point (degree j) A s) (bs : Finset (Finset Point)) (part : ∀ B,Maintained.Partition B (chunkSize j))
    (few : bs.card≤blockCap j) (ticket : ∀ p ∈ bs.biUnion id, point (tag p)=p)
    (pub : SubPublished s A tag (catalogs (catalogsOf bs part))) (bounded : ∀ x ∈ s.endpoints.root.forget.keys,x ∈ Icc (-1) 1)
    (i : ℕ) (U : Finset ℕ) (inside : ∀ u,s.db.links.actual.owner i=some u → u ∈ U) :
    let z := discard hp point s i
    z.time+bank hp (2*j^4) U z.ret.db≤bank hp (2*j^4) U s.db+48+(6*hp.factor+32)*logBudget (j^4)+hp.factor*(D (j^4)+1) := by
  let old := s.db
  let next := BucketMemory.erase hp point old i
  have ⟨valid,_,canon,owners,price⟩ := BucketMemory.erase_ok hp point old v.store v.distinct i
  have smaller : bad U next.ret.links≤bad U old.links := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.card_le_card
    intro a ha
    obtain ⟨held,off⟩ := ((Registry.populations valid.1 u).2.2.1 a).mp ha
    rw [canon] at off; rw [owners] at held
    by_cases hit : a=i
    · subst a; simp at held
    · rw [Function.update_of_ne hit] at held; exact ((Registry.populations v.store.1 u).2.2.1 a).mpr ⟨held,off⟩
  have total := Nat.mul_le_mul_left (2*rate hp (2*j^4)) smaller
  have cap := sub_history hj hp point tag s v bounded bs part few ticket pub
  have work := price U inside
  have limit : (old.links.actual.owner i).elim 0 (fun u => (6*hp.factor+32)*logBudget (old.heaps u).epoch.live+hp.factor*(D (old.heaps u).epoch.history+1))
      ≤ (6*hp.factor+32)*logBudget (j^4)+hp.factor*(D (j^4)+1) := by
    cases atU : old.links.actual.owner i with
    | none => exact Nat.zero_le _
    | some u =>
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Rebuild.logBudget_mono ((old.heaps u).epoch.subset.trans (cap u))))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (mono (cap u)) 1))
  change next.time+credit hp U next.ret≤credit hp U old+47+_ at work
  change next.time+1+(credit hp U next.ret+2*rate hp (2*j^4)*bad U next.ret.links) ≤ credit hp U old+2*rate hp (2*j^4)*bad U old.links+48+_+_
  omega

end DCH.IntervalTree.Maintenance
