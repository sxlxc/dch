module

public import DCH.Kinetic.BaseStore

/-! Cached queries need a fresh upper-chain search only on first access or
on expiration. Insertion and rebuilding always refresh a cache whose time
has already been initialized. Equality at expiration selects the new line. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Tournament Rebuild

def cacheRead {K} (I : Incremental K) (s : K) (u : ℝ) : Option Record → TimeM ℕ (Option Record)
  | none => I.seek s u
  | some r => if (u : WithTop ℝ) < r.2 then ⟨some r,0⟩ else I.seek s u

theorem cacheRead_ok {K} (I : Incremental K) {s S t v} (rep : I.rep s S)
    (ok : cacheOK S v t) (u : ℝ) (forward : MonotoneTime t u) :
    let z := cacheRead I s u v
    SeekOK S u z.ret ∧ z.time + I.factor*searchBank S.card (baseUnits S (some u)) ≤
      I.factor*searchBank S.card (baseUnits S t) + I.factor := by
  obtain ⟨valid,work⟩ := I.seek_ok rep u
  have pay (hp : baseUnits S (some u) < baseUnits S t) :
      (I.seek s u).time + I.factor*searchBank S.card (baseUnits S (some u)) ≤
        I.factor*searchBank S.card (baseUnits S t) + I.factor := by
    have cost := Nat.mul_le_mul_left I.factor (searchBank_spend (n := S.card) hp)
    rw [Nat.mul_add] at cost; omega
  have onEmpty (he : S = ∅) (miss : v = none) :
      (cacheRead I s u v).time + I.factor*searchBank S.card (baseUnits S (some u)) ≤
        I.factor*searchBank S.card (baseUnits S t) + I.factor := by
    subst S; rw [miss]; change (I.seek s u).time + _ ≤ _
    have zero : baseUnits ∅ (some u) = 0 := by simp [baseUnits,futureLines]
    have small : logBudget 0 = 1 := by decide
    rw [Finset.card_empty,small,mul_one] at work
    simp [zero,searchBank]; omega
  cases t with
  | none =>
    change v = none at ok
    refine ⟨by simpa [ok,cacheRead] using valid,?_⟩
    by_cases he : S = ∅
    · exact onEmpty he ok
    · rw [ok]; apply pay
      change (futureLines S u).card < (if S = ∅ then 0 else S.card+1)
      rw [ite_eq_right he]
      exact Nat.lt_succ_of_le (Finset.card_le_card (show futureLines S u ⊆ S from by classical exact Finset.filter_subset ..))
  | some t =>
    change SeekOK S t v at ok
    have earlier : t ≤ u := forward t (by simp)
    cases v with
    | none => exact ⟨valid,onEmpty (ok.vacant.1 rfl) rfl⟩
    | some r =>
      obtain ⟨a,rec⟩ := ok.answer r rfl
      subst r
      by_cases use : ↑u < a.expires
      · have keep : (cacheRead I s u (some (record a))) = ⟨some (record a),0⟩ := by simp [cacheRead,record,use]
        rw [keep]
        refine ⟨⟨by simp; exact Finset.nonempty_iff_ne_empty.mp ⟨_,a.stored⟩,
          fun _ he => ⟨a.reuse earlier use,(record_reuse ..).trans (Option.some.inj he)⟩⟩,?_⟩
        have le := Nat.mul_le_mul_left I.factor (searchBank_mono S.card (Finset.card_le_card (future_antitone S earlier)))
        change 0 + I.factor*searchBank S.card (futureLines S u).card ≤
          I.factor*searchBank S.card (futureLines S t).card + I.factor
        omega
      · have run : cacheRead I s u (some (record a)) = I.seek s u := by simp [cacheRead,record,use]
        rw [run]; exact ⟨valid,pay (expired_spends a earlier (le_of_not_gt use))⟩

theorem SeekOK.minimum {S u v} (ok : SeekOK S u v) : Minimum S u (v.map Prod.fst) := by
  cases v with
  | none => exact ok.vacant.1 rfl
  | some r => obtain ⟨a,rfl⟩ := ok.answer r rfl; exact ⟨a.stored,a.active⟩

def BaseStore.query {K} (I : Incremental K) (s : BaseStore K) (u : ℝ) : TimeM ℕ (BaseStore K × Option Point) :=
  let call := cacheRead I s.chain u s.cache
  ⟨({s with time := some u, cache := call.ret},call.ret.map Prod.fst),call.time+3⟩

theorem BaseStore.query_ok {K} (I : Incremental K) {s S t n} (ok : BaseStore.Rep I s S t n)
    (u : ℝ) (forward : MonotoneTime t u) :
    let z := s.query I u
    z.ret.1.Rep I S (some u) n ∧ Minimum S u z.ret.2 ∧
      z.time + z.ret.1.credit I ≤ s.credit I + 24*(I.factor+1) := by
  obtain ⟨set,clock,nd,cap,rep,cached⟩ := ok
  obtain ⟨hit,cost⟩ := cacheRead_ok I rep cached u forward
  refine ⟨⟨set,rfl,nd,cap,rep,hit⟩,hit.minimum,?_⟩
  change (cacheRead I s.chain u s.cache).time+3 + (I.potential s.chain s.contents +
    I.factor*searchBank s.contents.card (baseUnits s.contents (some u))) ≤ _
  unfold BaseStore.credit; rw [set,clock]; omega

end DCH.Kinetic
