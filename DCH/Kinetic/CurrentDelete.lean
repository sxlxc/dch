module

public import DCH.Kinetic.CurrentHeap

/-! The triggering deletion pays for rebuilding the secondary at the same
kinetic time, disposing of its old records, and carrying out the dictionary
update. The estimates are in the number of currently live lines. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Rebuild Columns Dictionary

theorem CurrentHeap.erase_ok {H} (A : Instance H logBudget) {s S t} (ok : CurrentHeap.Rep A s S t)
    {p : Point} (member : p ∈ S) :
    let z := s.erase A p
    z.ret.Rep A (S.erase p) t ∧ z.time+z.ret.credit A ≤ s.credit A+64*(A.factor+1)*logBudget S.card := by
  obtain ⟨wf,set,sz,clock,heap⟩ := ok
  let keys := Tree.erase (compare (toLex p)) s.keys
  obtain ⟨kwf,ks,kcost⟩ := Dictionary.erase_correct s.keys wf p
  change keys.1.WF compare at kwf
  change contents keys.1 = (contents s.keys).erase p at ks
  change keys.2 ≤ 4*((contents s.keys).card+1).log2+2 at kcost
  rw [set] at ks kcost
  have size := Finset.card_erase_add_one member
  have live : 0 < s.sizes.live := by omega
  let m := s.sizes.live-1
  have mcount : (S.erase p).card = m := by dsimp [m]; omega
  have kn : keys.1.size = m := (size_eq_card _ kwf).trans (congrArg Finset.card ks |>.trans mcount)
  have sizeof : m+1 = S.card := by omega
  have mpos : 1 ≤ logBudget m := Nat.le_add_right ..
  have lpos : 1 ≤ logBudget S.card := Nat.le_add_right ..
  have sizeLog := Nat.log_le_clog 2 (S.card+1)
  rw [Nat.log2_eq_log_two] at kcost
  have dc : Nat.clog 2 (S.card+1) ≤ logBudget S.card := Nat.le_add_left ..
  have reserve := Nat.mul_le_mul_left (12*(A.factor+1)) (delete_credit s.sizes live)
  rw [sz] at reserve
  have f := Nat.mul_le_mul_left A.factor lpos
  have dens := s.sizes.density
  have budget := (history_bounds s.sizes).2
  rw [sz] at dens budget
  by_cases trigger : s.sizes.rebuildDue
  · have nextHist : s.sizes.delete.history = m := by simp [Epoch.delete,trigger,m]
    have nextLive : s.sizes.delete.live = m := by simp [Epoch.delete,trigger,m]
    obtain ⟨nd,records,len⟩ := survivors_ok keys.1 kwf
    obtain ⟨put,work⟩ := A.load_ok (survivors keys.1) (A.empty_rep s.time) nd (by simp)
    rw [records,ks,Finset.empty_union,len,kn,Nat.zero_add,clock] at put
    rw [len,kn,Nat.zero_add,A.empty_credit,Nat.zero_add] at work
    have initial : s.sizes.rebuildCost = m*logBudget m := by simp [Epoch.rebuildCost,trigger,m]
    rw [initial] at reserve
    have used := A.space_bound heap
    have capacity := Nat.mul_le_mul_left A.factor (show s.sizes.history+1 ≤ 2*m+3 by omega)
    have nm := Nat.mul_le_mul_left m mpos
    have fm := Nat.mul_le_mul_left A.factor nm
    unfold CurrentHeap.erase; dsimp only; rw [ite_eq_left trigger]
    refine ⟨⟨kwf,ks,nextLive.trans mcount.symm,clock,?_⟩,?_⟩
    · rw [nextHist]; simpa only [clock] using put
    · change keys.2 + (A.load (A.empty s.time) (survivors keys.1)).time + keys.1.size + A.space s.heap +3 +
        (A.potential (A.load (A.empty s.time) (survivors keys.1)).ret + 12*(A.factor+1)*s.sizes.delete.potential) ≤
        A.potential s.heap + 12*(A.factor+1)*s.sizes.potential+64*(A.factor+1)*logBudget S.card
      rw [kn]
      nlinarith
  · have nextHist : s.sizes.delete.history = s.sizes.history := by simp [Epoch.delete,trigger]
    have nextLive : s.sizes.delete.live = m := by simp [Epoch.delete,trigger,m]
    obtain ⟨valid,time⟩ := A.delete_ok heap p member
    have initial : s.sizes.rebuildCost = 0 := by simp [Epoch.rebuildCost,trigger]
    rw [initial,zero_add] at reserve
    have charge := Nat.mul_le_mul_left A.factor (Nat.add_le_add_right budget 1)
    unfold CurrentHeap.erase; dsimp only; rw [ite_eq_right trigger]
    refine ⟨⟨kwf,ks,nextLive.trans mcount.symm,clock,nextHist ▸ valid⟩,?_⟩
    change keys.2+(A.delete s.heap p).time+2 +
      (A.potential (A.delete s.heap p).ret+12*(A.factor+1)*s.sizes.delete.potential) ≤
      A.potential s.heap+12*(A.factor+1)*s.sizes.potential+64*(A.factor+1)*logBudget S.card
    nlinarith

end DCH.Kinetic
