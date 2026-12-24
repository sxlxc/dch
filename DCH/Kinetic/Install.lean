module

public import DCH.Kinetic.Retire

/-! After the carry, retire its entire prefix of old block representatives,
seek the joined block, and publish it in the chosen vacant or recycled slot. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Tournament

def Snapshot.publish {K H D h} (P : Primary K) {A : Instance H D} {t : ℝ} (s : Snapshot A (some t) h)
    (rs : List (Route h)) (r : Route h) (k : K) :=
  let clear := s.retire rs
  let answer := P.seek k t
  let install := clear.ret.write r answer.ret
  (install.ret,clear.time+answer.time+install.time)

theorem publish_ok {K H D h} (P : Primary K) {A : Instance H D} {t : ℝ} (s : Snapshot A (some t) h)
    (rs : List (Route h)) (r : Route h) (k : K) (nd : rs.Nodup) (space : r ∈ rs ∨ s.records.get r = none)
    (B : ℕ) (cap : s.metadata.active.card ≤ B) (rest : Finset Point)
    (left : s.metadata.active \ entriesAt s.records rs = rest) (room : rest.card+1 ≤ B) :
    let (out,work) := s.publish P rs r k
    SeekOK (P.lines k) t (out.records.get r) ∧
      out.metadata.active = entrySet (out.records.get r) ∪ rest ∧
      out.metadata.held ⊆ P.lines k ∪ s.metadata.held ∧
      (∀ j, read out.events j = if j=r then endpoint (out.records.get r) else
        if j ∈ rs then ⊤ else read s.events j) ∧
      (∀ j, j ≠ r → out.records.get j = if j ∈ rs then none else s.records.get j) ∧
      work + storeCredit A (2*B) out.metadata out.heap.data ≤ storeCredit A (2*B) s.metadata s.heap.data +
        (9*storeCharge A (2*B)+10*h+5)*(rs.length+1) + P.factor*logBudget (P.weight k) := by
  let clear := s.retire rs
  let ans := P.seek k t
  let out := clear.ret.write r ans.ret
  obtain ⟨event,record',active,held,cost⟩ := s.retire_spec rs nd B cap
  have success := P.seek_ok k t
  have ce : clear.ret.metadata.active = rest := active.trans left
  have un : clear.ret.records.get r = none := by
    rw [show clear.ret.records.get r = _ from record' r]; rcases space with hm|he <;> simp_all
  have fit : (entrySet ans.ret ∪ (clear.ret.metadata.active \ entrySet (clear.ret.records.get r))).card ≤ B := by
    rw [ce,un]; simp only [entrySet,Option.map_none,Option.toFinset_none,Finset.sdiff_empty]
    have hc := Finset.card_union_le (entrySet ans.ret) rest
    have ha : (entrySet ans.ret).card ≤ 1 := success.count
    exact hc.trans ((Nat.add_le_add_right ha _).trans (by omega))
  obtain ⟨ev,ca,ac,hd,wk⟩ := clear.ret.write_spec r ans.ret B (ce ▸ (by omega)) fit
  have here : out.ret.records.get r = ans.ret := by simpa only [ite_true] using ca r
  change SeekOK _ _ (out.ret.records.get r) ∧ _
  refine ⟨here ▸ success,?_,hd.trans (Finset.union_subset_union success.stored held),?_,?_,?_⟩
  · change out.ret.metadata.active = entrySet (out.ret.records.get r) ∪ rest
    rw [here]; simpa only [un,entrySet,Option.map_none,Option.toFinset_none,Finset.sdiff_empty,ce] using ac
  · intro j
    change read out.ret.events j = if j=r then endpoint (out.ret.records.get r) else _
    rw [here]; exact (ev j).trans (by rw [show read clear.ret.events j = _ from event j])
  · intro j hj; exact (ca j).trans ((ite_eq_right hj).trans (record' j))
  · have cs := P.seek_cost k t
    change out.time + storeCredit A (2*B) out.ret.metadata out.ret.heap.data ≤ _ at wk
    change clear.time + storeCredit A (2*B) clear.ret.metadata clear.ret.heap.data ≤ _ at cost
    change clear.time+ans.time+out.time+storeCredit A (2*B) out.ret.metadata out.ret.heap.data ≤ _
    change ans.time ≤ _ at cs
    rw [Nat.mul_add,Nat.mul_one]; omega

end DCH.Kinetic
