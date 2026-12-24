module

public import DCH.Kinetic

/-! Local historical caps for a secondary kinetic heap. A retained line
can be reactivated without reinsertion. History also counts lines that
have been physically deleted from the secondary. -/

@[expose] public section

namespace DCH.Rebuild

variable {α : Type} [DecidableEq α]

structure Secondary (α : Type) [DecidableEq α] where
  active : Finset α
  held : Finset α
  history : ℕ
  included : active ⊆ held
  inserted : held.card ≤ history
  density : history ≤ 2 * active.card

namespace Secondary

def empty : Secondary α := ⟨∅,∅,0,by simp,by simp,by simp⟩

def potential (s : Secondary α) := 2*(s.history-s.active.card)

/-- Used on every active-set edit, before the next black-box operation.
A periodic snapshot reinstalls only active lines. A removal can trigger
a snapshot even when the removed handle has already been physically freed. -/
def normalize (active held : Finset α) (history : ℕ) (included : active ⊆ held)
    (inserted : held.card ≤ history) : Secondary α :=
  if h : 2*active.card < history then
    ⟨active,active,active.card,by rfl,le_rfl,by omega⟩
  else ⟨active,held,history,included,inserted,le_of_not_gt h⟩

def reclaim (active : Finset α) (hist : ℕ) := if 2*active.card < hist then hist else 0

@[simp] theorem normalize_active (a h : Finset α) (k : ℕ) (i : a ⊆ h) (j : h.card ≤ k) :
    (normalize a h k i j).active = a := by unfold normalize; split <;> rfl

theorem normalize_retained (a h : Finset α) (k : ℕ) (i : a ⊆ h) (j : h.card ≤ k) :
    (normalize a h k i j).held ⊆ h := by unfold normalize; split <;> simp_all

theorem normalize_work (a h : Finset α) (k : ℕ) (i : a ⊆ h) (j : h.card ≤ k) :
    reclaim a k + (normalize a h k i j).potential ≤ 2*(k-a.card) := by
  have le := (Finset.card_le_card i).trans j
  unfold normalize reclaim potential
  split <;> simp_all
  omega

def activate (s : Secondary α) (x : α) : Secondary α :=
  let A := insert x s.active
  let H := insert x s.held
  let hist := if x ∈ s.held then s.history else s.history+1
  normalize A H hist (Finset.insert_subset_insert x s.included) (by
    by_cases h : x ∈ s.held
    · simpa [hist,H,h] using s.inserted
    · simp [hist,H,h,Finset.card_insert_of_notMem h,s.inserted])

def deactivate (s : Secondary α) (x : α) (physical : Bool) : Secondary α :=
  let A := s.active.erase x
  let H := if physical then s.held.erase x else s.held
  normalize A H s.history (by
    intro a ha
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
    cases physical
    · exact s.included hm
    · exact Finset.mem_erase.mpr ⟨hne,s.included hm⟩) (by
      cases physical
      · exact s.inserted
      · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans s.inserted)

theorem activate_credit (s : Secondary α) (x : α) :
    let h := if x ∈ s.held then s.history else s.history+1
    reclaim (insert x s.active) h + (s.activate x).potential ≤ s.potential+2 := by
  unfold activate
  dsimp only
  apply (normalize_work ..).trans
  unfold potential
  have h₁ := Finset.card_le_card (s.active.subset_insert x)
  split <;> omega

theorem deactivate_credit (s : Secondary α) (x : α) (physical : Bool) :
    reclaim (s.active.erase x) s.history + (s.deactivate x physical).potential ≤ s.potential+2 := by
  unfold deactivate
  apply (normalize_work ..).trans
  have h₁ : s.active.card ≤ (s.active.erase x).card+1 := by
    by_cases hm : x ∈ s.active
    · rw [Finset.card_erase_of_mem hm]; omega
    · simp [Finset.erase_eq_of_notMem hm]
  unfold potential
  omega

theorem activate_semantics (s : Secondary α) (x : α) :
    (s.activate x).active = insert x s.active ∧ (s.activate x).held ⊆ insert x s.held :=
  ⟨normalize_active ..,normalize_retained ..⟩

theorem deactivate_semantics (s : Secondary α) (x : α) (physical : Bool) :
    (s.deactivate x physical).active = s.active.erase x ∧
      (s.deactivate x physical).held ⊆ (if physical then s.held.erase x else s.held) :=
  ⟨normalize_active ..,normalize_retained ..⟩

end Secondary

/-- Historical capacity at every completed edit. Rebuilding a secondary
with any insertion budget I(2B) costs O(I(2B)) amortized per edit, even
if many stale handles have already been physically deleted. -/
theorem secondary_history (s : Secondary α) (B : ℕ) (activeCap : s.active.card ≤ B) :
    s.history ≤ 2*B ∧ s.held.card ≤ 2*B ∧
    (∀ x : α, let h := if x ∈ s.held then s.history else s.history+1
      Secondary.reclaim (insert x s.active) h + (s.activate x).potential ≤ s.potential+2) ∧
    (∀ x : α, ∀ physical, Secondary.reclaim (s.active.erase x) s.history +
      (s.deactivate x physical).potential ≤ s.potential+2) :=
  ⟨s.density.trans (Nat.mul_le_mul_left _ activeCap),s.inserted.trans (s.density.trans
    (Nat.mul_le_mul_left _ activeCap)),s.activate_credit,s.deactivate_credit⟩

end DCH.Rebuild

/-- If a new physical insertion is required, the preceding state has room
below 2B. The black box never receives even a transient (2B+1)-st insertion. -/
theorem DCH.Rebuild.Secondary.activate_history_cap {α : Type} [DecidableEq α]
    (s : DCH.Rebuild.Secondary α) (x : α) (B : ℕ) (cap : (insert x s.active).card ≤ B) :
    (if x ∈ s.held then s.history else s.history+1) ≤ 2*B := by
  have h := s.density
  split
  next =>
    have := Finset.card_le_card (s.active.subset_insert x)
    omega
  next hn =>
    have hx : x ∉ s.active := fun hx => hn (s.included hx)
    rw [Finset.card_insert_of_notMem hx] at cap
    omega
