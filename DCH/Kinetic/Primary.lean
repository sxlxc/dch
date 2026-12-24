module

public import DCH.Kinetic.ForwardCredit

/-! Primary Join-Delete block interface required by the kinetic construction.
The geometry observes point values. Physical scans start with the location
returned by seek and follow its stored references, one read per hop. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Tournament

structure SeekOK (B : Finset Point) (t : ℝ) (value : Option Record) : Prop where
  vacant : value = none ↔ B = ∅
  answer : ∀ a, value = some a → ∃ z : RightAnswer B t, record z = a

structure Primary (K : Type) where
  lines : K → Finset Point
  weight : K → ℕ
  bank : K → ℕ
  empty : K
  singleton : Point → TimeM ℕ K
  join : K → K → TimeM ℕ K
  erase : K → Point → TimeM ℕ K
  seek : K → ℝ → TimeM ℕ (Option Record)
  /-- Geometric observation used in the specification of a scan. -/
  previous : K → Point → Option Point
  /-- A physical location carries, or references, the returned input line. -/
  Location : Type
  point : Location → Point
  name : Location → ℕ
  restore : Point → ℕ → Location
  restore_name : ∀ a, restore (point a) (name a) = a
  resident : K → Location → Prop
  seekLocated : K → ℝ → TimeM ℕ (Option (Location × WithTop ℝ))
  follow : K → Location → TimeM ℕ (Option Location)
  factor : ℕ
  fit : ∀ k, (lines k).card ≤ weight k
  empty_set : lines empty = ∅
  empty_weight : weight empty = 0
  empty_bank : bank empty = 0
  leaf_set : ∀ a, lines (singleton a).ret = {a}
  leaf_weight : ∀ a, weight (singleton a).ret = 1
  leaf_cost : ∀ a, (singleton a).time + bank (singleton a).ret ≤ factor
  join_set : ∀ a b, Disjoint (lines a) (lines b) → lines (join a b).ret = lines a ∪ lines b
  join_weight : ∀ a b, weight (join a b).ret = weight a + weight b
  join_cost : ∀ a b, (join a b).time + bank (join a b).ret ≤ bank a+bank b+factor*(weight a+weight b)
  erase_set : ∀ k p, p ∈ lines k → lines (erase k p).ret = (lines k).erase p
  erase_weight : ∀ k p, p ∈ lines k → weight (erase k p).ret = weight k
  erase_cost : ∀ k p, p ∈ lines k →
    (erase k p).time + bank (erase k p).ret ≤ bank k+factor*logBudget (weight k)
  seek_ok : ∀ k t, SeekOK (lines k) t (seek k t).ret
  seek_cost : ∀ k t, (seek k t).time ≤ factor*logBudget (weight k)
  previous_ok : ∀ k p (_hp : p ∈ upperVertices (lines k)),
    match previous k p with
    | none => ∀ q ∈ upperVertices (lines k), p.1 ≤ q.1
    | some q => Adjacent (upperVertices (lines k)) q p
  seek_location : ∀ k t,
    (seekLocated k t).ret.map (fun r => (point r.1,r.2)) = (seek k t).ret
  seek_resident : ∀ k t z, z ∈ (seekLocated k t).ret → resident k z.1
  seek_ticks : ∀ k t, (seekLocated k t).time ≤ (seek k t).time
  follow_value : ∀ k a, resident k a → (follow k a).ret.map point = previous k (point a)
  follow_resident : ∀ k a, resident k a → ∀ b ∈ (follow k a).ret, resident k b
  follow_ticks : ∀ k a, resident k a → (follow k a).time ≤ 1
  space : K → ℕ
  space_ok : ∀ k, space k ≤ factor*(weight k+1)

/-- The neighbor in the walk is exactly the line handle returned by the
block store. -/
def Primary.prev {K} (P : Primary K) (k : K) (p : Point) (hp : p ∈ upperVertices (P.lines k)) :
    Previous (P.lines k) p :=
  match h : P.previous k p with
  | none => .first (by simpa [h] using P.previous_ok k p hp)
  | some q => .edge q (by simpa [h] using P.previous_ok k p hp)

theorem SeekOK.stored {B t a} (ok : SeekOK B t a) : entrySet a ⊆ B := by
  cases a with
  | none => simp [entrySet]
  | some v =>
    obtain ⟨z,eq⟩ := ok.answer v rfl
    simpa [←eq,entrySet,record] using z.stored

theorem SeekOK.count {B t a} (ok : SeekOK B t a) : (entrySet a).card ≤ 1 := by
  cases a <;> simp [entrySet]

end DCH.Kinetic
