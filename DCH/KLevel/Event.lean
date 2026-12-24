module

public import DCH.KLevel.Order

/-! The first contact and the rank-k partition across a crossing. -/

@[expose] public section

noncomputable section

namespace DCH.KLevel

/-- Two distinct crossings are allowed at the same time, provided they have
different heights. A crossing of three distinct lines is excluded. -/
def Simple (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ∀ t,
    dual a t = dual b t → dual a t ≠ dual c t

structure Partition (S : Finset Point) (rank : ℕ) where
  low : Finset Point
  mid : Point
  high : Finset Point
  start : Option ℝ
  cover : ∀ a, a ∈ S ↔ a ∈ low ∨ a = mid ∨ a ∈ high
  apart : Disjoint low high
  size : low.card = rank
  before : ∀ a ∈ low, RightOrder start a mid
  after : ∀ a ∈ high, RightOrder start mid a

namespace Partition

variable {S : Finset Point} {rank : ℕ}

theorem mid_mem (s : Partition S rank) : s.mid ∈ S := (s.cover _).2 (Or.inr (Or.inl rfl))

theorem mid_not_low (s : Partition S rank) : s.mid ∉ s.low :=
  fun h => (s.before _ h).ne rfl

theorem mid_not_high (s : Partition S rank) : s.mid ∉ s.high :=
  fun h => (s.after _ h).ne rfl

theorem low_mem (s : Partition S rank) {a} (h : a ∈ s.low) : a ∈ S := (s.cover _).2 (Or.inl h)

theorem high_mem (s : Partition S rank) {a} (h : a ∈ s.high) : a ∈ S := (s.cover _).2 (Or.inr (Or.inr h))

def expires (s : Partition S rank) : WithTop ℝ :=
  min (s.low.inf (fun a => endTime a s.mid)) (s.high.inf (endTime s.mid))

theorem low_bound (s : Partition S rank) {a} (h : a ∈ s.low) : s.expires ≤ endTime a s.mid :=
  (min_le_left ..).trans (Finset.inf_le h)

theorem high_bound (s : Partition S rank) {a} (h : a ∈ s.high) : s.expires ≤ endTime s.mid a :=
  (min_le_right ..).trans (Finset.inf_le h)

/-- Membership on the closed k-level, permitting ties at segment endpoints.
The number of strictly lower lines is at most rank, with at least rank+1
lines weakly below. -/
def AtRank (S : Finset Point) (rank : ℕ) (p : Point) (t : ℝ) : Prop :=
  p ∈ S ∧ (S.filter (fun a => dual a t < dual p t)).card ≤ rank ∧
    rank+1 ≤ (S.filter (fun a => dual a t ≤ dual p t)).card

theorem atRank (s : Partition S rank) (t : ℝ) (hl : ClosedPast s.start t) (hr : ↑t ≤ s.expires) :
    AtRank S rank s.mid t := by
  have lo : ∀ a ∈ s.low, dual a t ≤ dual s.mid t :=
    fun a ha => ordered_until (s.before a ha) _ hl (hr.trans (s.low_bound ha))
  have hi : ∀ a ∈ s.high, dual s.mid t ≤ dual a t :=
    fun a ha => ordered_until (s.after a ha) _ hl (hr.trans (s.high_bound ha))
  refine ⟨s.mid_mem,?_,?_⟩
  · apply le_trans _ s.size.le
    apply Finset.card_le_card
    intro a ha
    obtain ⟨ha,hlt⟩ := Finset.mem_filter.mp ha
    rcases (s.cover a).1 ha with hm|rfl|hm
    · exact hm
    · exact False.elim (hlt.false)
    · exact False.elim (hlt.not_ge (hi _ hm))
  · apply le_trans (show rank+1 ≤ (insert s.mid s.low).card by rw [Finset.card_insert_of_notMem s.mid_not_low,s.size])
    apply Finset.card_le_card
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|hm
    · exact Finset.mem_filter.mpr ⟨s.mid_mem,le_rfl⟩
    · exact Finset.mem_filter.mpr ⟨s.low_mem hm,lo _ hm⟩

inductive Hit (s : Partition S rank) (t : ℝ) where
  | below (a : Point) (mem : a ∈ s.low) (time : endTime a s.mid = ↑t)
  | above (a : Point) (mem : a ∈ s.high) (time : endTime s.mid a = ↑t)

theorem Hit.progress {s : Partition S rank} {t : ℝ} (hit : s.Hit t) : Past s.start t := by
  cases hit with
  | below a hm he => exact left_lt_end (s.before a hm) he
  | above a hm he => exact left_lt_end (s.after a hm) he

theorem Hit.stored {s : Partition S rank} {t : ℝ} (hit : s.Hit t) :
    ∃ a ∈ S, ∃ b ∈ S, edgeSlope a b = t := by
  have slope (a b : Point) (he : endTime a b = ↑t) : edgeSlope b a = t := by
    simpa [endTime,Parametric.lineBound,(hit_order he).1] using he
  cases hit with
  | below a hm he => exact ⟨_,s.mid_mem,_,s.low_mem hm,slope _ _ he⟩
  | above a hm he => exact ⟨_,s.high_mem hm,_,s.mid_mem,slope _ _ he⟩

theorem other_ne {s : Partition S rank} (simple : Simple S) {a b t}
    (ha : a ∈ S) (hb : b ∈ S) (h₁ : s.mid ≠ a) (h₂ : s.mid ≠ b) (h₃ : a ≠ b)
    (he : dual s.mid t = dual a t) : dual s.mid t ≠ dual b t :=
  simple _ s.mid_mem _ ha _ hb h₁ h₂ h₃ _ he

/-- Exchange the line that reaches the current line with its neighbor,
touching only the group in which the matching contact was returned. -/
def next (s : Partition S rank) (simple : Simple S) (t : ℝ) (ht : s.expires = ↑t) (hit : s.Hit t) :
    Partition S rank := by
  have hp := hit.progress.closed
  have lo (a : Point) (ha : a ∈ s.low) := ordered_until (s.before a ha) _ hp (ht.ge.trans (s.low_bound ha))
  have hi (a : Point) (ha : a ∈ s.high) := ordered_until (s.after a ha) _ hp (ht.ge.trans (s.high_bound ha))
  cases hit with
  | below a ha he =>
    obtain ⟨_,hEq,hord⟩ := hit_order he
    refine ⟨insert s.mid (s.low.erase a),a,s.high,some t,?_,?_,?_,?_,?_⟩
    · intro p
      rw [s.cover]
      simp only [Finset.mem_insert,Finset.mem_erase]
      by_cases h : p = a
      · subst p; simp [ha]
      · tauto
    · apply Finset.disjoint_left.mpr
      intro p hp hh
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact s.mid_not_high hh
      · exact Finset.disjoint_left.mp s.apart (Finset.mem_erase.mp hp).2 hh
    · rw [Finset.card_insert_of_notMem (fun h => s.mid_not_low (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem ha]
      have := s.size
      have := Finset.card_pos.mpr ⟨_,ha⟩; omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact hord
      · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
        have hn := other_ne simple (s.low_mem ha) (s.low_mem hm) (s.before a ha).ne.symm
          (s.before p hm).ne.symm hne.symm hEq.symm
        exact Or.inl ((lo p hm).lt_of_ne hn.symm |>.trans_eq hEq.symm)
    · intro p hm
      have hn := other_ne simple (s.low_mem ha) (s.high_mem hm) (s.before a ha).ne.symm
        (s.after p hm).ne (fun e => Finset.disjoint_left.mp s.apart ha (e ▸ hm)) hEq.symm
      exact Or.inl (hEq.trans_lt ((hi p hm).lt_of_ne hn))
  | above a ha he =>
    obtain ⟨_,hEq,hord⟩ := hit_order he
    refine ⟨s.low,a,insert s.mid (s.high.erase a),some t,?_,?_,s.size,?_,?_⟩
    · intro p
      rw [s.cover]
      simp only [Finset.mem_insert,Finset.mem_erase]
      by_cases h : p = a
      · subst p; simp [ha]
      · tauto
    · apply Finset.disjoint_left.mpr
      intro p hp hh
      rcases Finset.mem_insert.mp hh with rfl|hh
      · exact s.mid_not_low hp
      · exact Finset.disjoint_left.mp s.apart hp (Finset.mem_erase.mp hh).2
    · intro p hm
      have hn := other_ne simple (s.high_mem ha) (s.low_mem hm) (s.after a ha).ne
        (s.before p hm).ne.symm (fun e => Finset.disjoint_left.mp s.apart hm (e ▸ ha)) hEq
      exact Or.inl (((lo p hm).lt_of_ne hn.symm).trans_eq hEq)
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact hord
      · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
        have hn := other_ne simple (s.high_mem ha) (s.high_mem hm) (s.after a ha).ne
          (s.after p hm).ne hne.symm hEq
        exact Or.inl (hEq.symm.trans_lt ((hi p hm).lt_of_ne hn))

end Partition
end DCH.KLevel

namespace DCH.KLevel.Partition

@[simp] theorem next_start {S rank} (s : Partition S rank) (g : Simple S)
    (t : ℝ) (ht : s.expires = ↑t) (h : s.Hit t) : (s.next g t ht h).start = some t := by
  cases h <;> rfl

theorem next_line_ne {S rank} (s : Partition S rank) (g : Simple S)
    (t : ℝ) (ht : s.expires = ↑t) (h : s.Hit t) : (s.next g t ht h).mid ≠ s.mid := by
  cases h with
  | below a ha he => exact (s.before a ha).ne
  | above a ha he => exact (s.after a ha).ne.symm

end DCH.KLevel.Partition
