module

public import DCH.Kinetic.Primary

/-! Public deletion given the owning block handle. Re-seeking after deletion
updates the cached endpoint even when the removed line was the next neighbor. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Tournament

def deleteAt {K H D h} (P : Primary K) (A : Instance H D) {t : ℝ} {s} (st : Store A (some t) s)
    (blocks : Cache K h) (tree : Tournament.Tree h) (cache : Cache (Option Record) h)
    (r : Route h) (p : Point) :=
  let k := blocks.get r
  let del := P.erase k p
  let ans := P.seek del.ret t
  let change := forceSlot A st tree cache r p ans.ret
  let put := blocks.put r del.ret
  (put.ret,change.1,change.2.1,(h+1)+del.time+ans.time+change.2.2+put.time)

theorem deleteAt_ok {K H D h} (P : Primary K) (A : Instance H D) (mon : Monotone D) {t : ℝ} {s}
    (st : Store A (some t) s) (blocks : Cache K h) (tree : Tournament.Tree h) (cache : Cache (Option Record) h)
    (r : Route h) (p : Point) (member : p ∈ P.lines (blocks.get r)) (valid : Valid tree)
    (rest live : Finset Point) (partition : live = P.lines (blocks.get r) ∪ rest)
    (other : Disjoint (P.lines (blocks.get r)) rest) (safe : s.held ⊆ live)
    (outside : Finset Point) (own : outside ⊆ rest)
    (act : s.active = entrySet (cache.get r) ∪ outside)
    (oldOK : SeekOK (P.lines (blocks.get r)) t (cache.get r))
    (B : ℕ) (space : outside.card+1 ≤ B) :
    let k := blocks.get r
    let (after,x,ns,work) := deleteAt P A st blocks tree cache r p
    (∀ j, P.lines (after.get j) = if j=r then (P.lines k).erase p else P.lines (blocks.get j)) ∧
      (∀ j, P.weight (after.get j) = P.weight (blocks.get j)) ∧
      Valid x.events ∧ (∀ j, read x.events j = if j=r then endpoint (x.records.get r) else read tree j) ∧
      SeekOK ((P.lines k).erase p) t (x.records.get r) ∧
      (∀ j, j ≠ r → x.records.get j = cache.get j) ∧
      A.rep x.secondary ns.held (some t) ns.history ∧ ns.active = entrySet (x.records.get r) ∪ outside ∧
      ns.held ⊆ live.erase p ∧
      work + (P.bank (after.get r) + storeCredit A (2*B) ns x.secondary +
        scanUnit A B h*(unseen (P.lines (after.get r)) t).card) ≤
        (P.bank k + storeCredit A (2*B) s st.data + scanUnit A B h*(unseen (P.lines k) t).card) +
        2*P.factor*logBudget (P.weight k) + 13*storeCharge A (2*B)+14*h+8+A.factor*(D (2*B)+1) := by
  let k := blocks.get r
  let del := P.erase k p
  let ans := P.seek del.ret t
  let change := forceSlot A st tree cache r p ans.ret
  let put := blocks.put r del.ret
  have hs : P.lines del.ret = (P.lines k).erase p := P.erase_set k p member
  have hw : P.weight del.ret = P.weight k := P.erase_weight k p member
  have answer : SeekOK ((P.lines k).erase p) t ans.ret := hs ▸ P.seek_ok del.ret t
  have keep : p ∉ outside := fun hh => Finset.disjoint_left.mp other member (own hh)
  have dis : Disjoint (entrySet (cache.get r)) outside := other.mono oldOK.stored own
  have remove : s.active.erase p \ entrySet (cache.get r) = outside := by
    ext a
    simp only [Finset.mem_sdiff,Finset.mem_erase,act,Finset.mem_union]
    constructor
    · rintro ⟨⟨_,h|h⟩,hn⟩
      · contradiction
      · exact h
    · intro hh; exact ⟨⟨fun e => keep (e ▸ hh),Or.inr hh⟩,fun h => Finset.disjoint_left.mp dis h hh⟩
  have cap₁ : s.active.card ≤ B := by
    rw [act]; have := Finset.card_union_le (entrySet (cache.get r)) outside
    have := oldOK.count; omega
  have cap₂ : (entrySet ans.ret ∪ (s.active.erase p \ entrySet (cache.get r))).card ≤ B := by
    rw [remove]; have := Finset.card_union_le (entrySet ans.ret) outside; have := answer.count; omega
  have fresh : entrySet ans.ret ⊆ live.erase p :=
    answer.stored.trans (Finset.erase_subset_erase p (partition ▸ Finset.subset_union_left))
  obtain ⟨vt,readEv,readCache,hr,ha,hf,ht⟩ := forceSlot_ok A mon st tree cache r p ans.ret valid live safe fresh B cap₁ cap₂
  change ∀ j, change.1.records.get j = _ at readCache
  have cr : change.1.records.get r = ans.ret := by simpa using readCache r
  have br : put.ret.get r = del.ret := by simp [put,Cache.get_put]
  change (∀ j, P.lines (put.ret.get j) = _) ∧ _
  refine ⟨?_,?_,vt,?_,?_,?_,hr,?_,hf,?_⟩
  · intro j; by_cases hj : j=r <;> simp_all [put,Cache.get_put]; rfl
  · change ∀ j, P.weight (put.ret.get j) = _
    intro j; by_cases hj : j=r <;> simp_all [put,Cache.get_put]; rfl
  · change ∀ j, read change.1.events j = if j=r then endpoint (change.1.records.get r) else read tree j
    rw [cr]; exact readEv
  · change SeekOK ((P.lines k).erase p) t (change.1.records.get r); rwa [cr]
  · intro j hj; exact (readCache j).trans (ite_eq_right hj)
  · change change.2.1.active = entrySet (change.1.records.get r) ∪ outside
    rw [cr]; exact ha.trans (congrArg (entrySet ans.ret ∪ ·) remove)
  · have hdel := P.erase_cost k p member
    have hseek := P.seek_cost del.ret t
    rw [hw] at hseek
    have hscan := Nat.mul_le_mul_left (scanUnit A B h)
      (Finset.card_le_card (unseen_mono (hs ▸ Finset.erase_subset p (P.lines k)) (le_refl t)))
    change change.2.2 + storeCredit A (2*B) change.2.1 change.1.secondary ≤ _ at ht
    change (h+1)+del.time+ans.time+change.2.2+put.time+
      (P.bank (put.ret.get r) + storeCredit A (2*B) change.2.1 change.1.secondary+
      scanUnit A B h*(unseen (P.lines (put.ret.get r)) t).card) ≤ _
    rw [br,show put.time = 3*h+1 from Cache.put_time ..]
    change del.time + P.bank del.ret ≤ P.bank k + P.factor*logBudget (P.weight k) at hdel
    change ans.time ≤ P.factor*logBudget (P.weight k) at hseek
    nlinarith

end DCH.Kinetic
