module

public import DCH.Kinetic.Instance

/-! Physical secondary-heap calls made by activation, lazy removal and
forced deletion, including the changes of both amortization potentials. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Envelope

def storeCredit {H D} (A : Instance H D) (limit : ℕ) (s : Secondary Point) (h : H) :=
  A.potential h + 2*storeCharge A limit * s.potential

/-- The retained bit on the line handle determines whether a physical
insertion is necessary. After that call, check the density threshold. -/
def activateData {H D} (A : Instance H D) {t s} (st : Store A t s) (p : Point) : TimeM ℕ H :=
  let first := if p ∈ s.held then pure st.data else A.insert st.data p
  let count := if p ∈ s.held then s.history else s.history+1
  let second := A.compact first.ret t (insert p s.active) count
  ⟨second.ret,1+first.time+second.time⟩

theorem activateData_ok {H D} (A : Instance H D) {t s} (st : Store A t s) (p : Point)
    (B : ℕ) (cap : (insert p s.active).card ≤ B) :
    let out := activateData A st p
    A.rep out.ret (s.activate p).held t (s.activate p).history ∧
      out.time + storeCredit A (2*B) (s.activate p) out.ret ≤
        storeCredit A (2*B) s st.data + 5*storeCharge A (2*B) + 1 := by
  let first : TimeM ℕ H := if p ∈ s.held then pure st.data else A.insert st.data p
  let count := if p ∈ s.held then s.history else s.history+1
  have hc : count ≤ 2*B := s.activate_history_cap p B cap
  have hr : A.rep first.ret (insert p s.held) t count ∧
      first.time + A.potential first.ret ≤ A.potential st.data + storeCharge A (2*B) := by
    by_cases hp : p ∈ s.held
    · simpa [first,count,hp] using st.correct
    · obtain ⟨hrep,ht⟩ := A.insert_ok st.correct p hp
      have hm := Nat.mul_le_mul_left A.factor (logBudget_mono hc)
      simp only [count,hp,ite_false] at hm
      exact ⟨by simpa [first,count,hp] using hrep,by simp only [first,hp,ite_false,storeCharge]; omega⟩
  have hi : (insert p s.held).card ≤ count := by
    by_cases hp : p ∈ s.held
    · simpa [count,hp] using s.inserted
    · simp [count,hp,Finset.card_insert_of_notMem hp,s.inserted]
  obtain ⟨hrep,ht⟩ := A.compact_ok hr.1 _ (Finset.insert_subset_insert p s.included) hi (2*B) hc
  refine ⟨hrep,?_⟩
  have hg := Nat.mul_le_mul_left (2*storeCharge A (2*B)) (s.activate_credit p)
  change 2*storeCharge A (2*B) * (Secondary.reclaim _ count + _) ≤ _ at hg
  rw [Nat.mul_add,Nat.mul_add] at hg
  change 1+first.time + (A.compact first.ret t (insert p s.active) count).time + _ ≤ _
  unfold storeCredit
  have h₁ := hr.2
  have he : (activateData A st p).ret = (A.compact first.ret t (insert p s.active) count).ret := rfl
  rw [he]
  omega

def deletionCharge {H D} (A : Instance H D) (n : ℕ) (physical : Bool) :=
  if physical then A.factor*(D n+1) else 0

def deactivateData {H D} (A : Instance H D) {t s} (st : Store A t s) (p : Point)
    (physical : Bool) : TimeM ℕ H :=
  let first := if physical = true ∧ p ∈ s.held then A.delete st.data p else pure st.data
  let second := A.compact first.ret t (s.active.erase p) s.history
  ⟨second.ret,1+first.time+second.time⟩

theorem deactivateData_ok {H D} (A : Instance H D) {t s} (st : Store A t s) (p : Point)
    (physical : Bool) (B : ℕ) (cap : s.active.card ≤ B) :
    let out := deactivateData A st p physical
    A.rep out.ret (s.deactivate p physical).held t (s.deactivate p physical).history ∧
      out.time + storeCredit A (2*B) (s.deactivate p physical) out.ret ≤
        storeCredit A (2*B) s st.data + 4*storeCharge A (2*B) + deletionCharge A s.history physical + 1 := by
  let first : TimeM ℕ H := if physical = true ∧ p ∈ s.held then A.delete st.data p else pure st.data
  let kept := if physical then s.held.erase p else s.held
  have hr : A.rep first.ret kept t s.history ∧
      first.time + A.potential first.ret ≤ A.potential st.data + deletionCharge A s.history physical := by
    cases physical
    · simpa [first,kept,deletionCharge] using st.correct
    · by_cases hp : p ∈ s.held
      · simpa [first,kept,hp,deletionCharge] using A.delete_ok st.correct p hp
      · simpa [first,kept,hp,Finset.erase_eq_of_notMem hp,deletionCharge] using st.correct
  have hi : kept.card ≤ s.history := by
    cases physical
    · exact s.inserted
    · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans s.inserted
  have hs : s.active.erase p ⊆ kept := by
    cases physical
    · exact (Finset.erase_subset _ _).trans s.included
    · exact Finset.erase_subset_erase _ s.included
  have hc := s.density.trans (Nat.mul_le_mul_left 2 cap)
  obtain ⟨hrep,ht⟩ := A.compact_ok hr.1 _ hs hi (2*B) hc
  refine ⟨hrep,?_⟩
  have hg := Nat.mul_le_mul_left (2*storeCharge A (2*B)) (s.deactivate_credit p physical)
  rw [Nat.mul_add,Nat.mul_add] at hg
  change 1+first.time + (A.compact first.ret t (s.active.erase p) s.history).time + _ ≤ _
  unfold storeCredit
  have h₁ := hr.2
  have he : (deactivateData A st p physical).ret = (A.compact first.ret t (s.active.erase p) s.history).ret := rfl
  rw [he]
  omega

/-- Heap representation proofs carry through the executable call even
outside a bounded epoch. The epoch bound is only needed for the cost. -/
def Store.activate {H D} {A : Instance H D} {t s} (st : Store A t s) (p : Point) :
    TimeM ℕ (Store A t (s.activate p)) :=
  let out := activateData A st p
  ⟨⟨out.ret,(activateData_ok A st p (insert p s.active).card le_rfl).1⟩,out.time⟩

def Store.deactivate {H D} {A : Instance H D} {t s} (st : Store A t s) (p : Point)
    (physical : Bool) : TimeM ℕ (Store A t (s.deactivate p physical)) :=
  let out := deactivateData A st p physical
  ⟨⟨out.ret,(deactivateData_ok A st p physical s.active.card le_rfl).1⟩,out.time⟩

end DCH.Kinetic
