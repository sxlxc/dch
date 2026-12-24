module

public import DCH.Kinetic.BlockEdit

/-! Remove the externally deleted line from the secondary even if it is a
stale retained answer, then refresh the affected block, including vacancies. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Tournament

def forceSlot {H D h} (A : Instance H D) {t s} (st : Store A t s) (tree : Tournament.Tree h)
    (cache : Cache (Option Record) h) (r : Route h) (dead : Point) (entry : Option Record) :=
  let forced := st.deactivate dead true
  let result := swapSlot A forced.ret tree cache r entry
  (result.1,result.2.1,forced.time+result.2.2)

theorem forceSlot_ok {H D h} (A : Instance H D) (mon : Monotone D) {t s} (st : Store A t s)
    (tree : Tournament.Tree h) (cache : Cache (Option Record) h) (r : Route h) (dead : Point)
    (entry : Option Record) (valid : Valid tree) (live : Finset Point) (safe : s.held ⊆ live)
    (fresh : entrySet entry ⊆ live.erase dead) (B : ℕ) (cap₁ : s.active.card ≤ B)
    (cap₂ : (entrySet entry ∪ (s.active.erase dead \ entrySet (cache.get r))).card ≤ B) :
    let (out,ns,work) := forceSlot A st tree cache r dead entry
    Valid out.events ∧ (∀ j, read out.events j = if j = r then endpoint entry else read tree j) ∧
      (∀ j, out.records.get j = if j = r then entry else cache.get j) ∧
      A.rep out.secondary ns.held t ns.history ∧
      ns.active = entrySet entry ∪ (s.active.erase dead \ entrySet (cache.get r)) ∧ ns.held ⊆ live.erase dead ∧
      work + storeCredit A (2*B) ns out.secondary ≤ storeCredit A (2*B) s st.data +
        13*storeCharge A (2*B)+10*h+6+A.factor*(D (2*B)+1) := by
  let forced := st.deactivate dead true
  let res := swapSlot A forced.ret tree cache r entry
  obtain ⟨ha,hh⟩ := s.deactivate_semantics dead true
  have cap := (Finset.card_le_card (Finset.erase_subset dead s.active)).trans cap₁
  obtain ⟨vq,hq,hc,rep,active,held,cost⟩ := swapSlot_ok A forced.ret tree cache r entry valid B
    (ha ▸ cap) (by simpa only [ha] using cap₂)
  have retired : (s.deactivate dead true).held ⊆ live.erase dead := hh.trans (Finset.erase_subset_erase _ safe)
  refine ⟨vq,hq,hc,rep,active.trans (by rw [ha]),held.trans (Finset.union_subset fresh retired),?_⟩
  have hf := (deactivateData_ok A st dead true B cap₁).2
  change forced.time + storeCredit A (2*B) (s.deactivate dead true) forced.ret.data ≤
    storeCredit A (2*B) s st.data + 4*storeCharge A (2*B) + A.factor*(D s.history+1)+1 at hf
  have hD := Nat.mul_le_mul_left A.factor (Nat.add_le_add_right (mon (s.density.trans (Nat.mul_le_mul_left 2 cap₁))) 1)
  change res.2.2 + storeCredit A (2*B) res.2.1 res.1.secondary ≤
    storeCredit A (2*B) (s.deactivate dead true) forced.ret.data + 9*storeCharge A (2*B)+10*h+5 at cost
  change forced.time + res.2.2 + storeCredit A (2*B) res.2.1 res.1.secondary ≤ _
  omega

end DCH.Kinetic
