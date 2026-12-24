module

public import DCH.Kinetic.PrimaryJoin

/-! Reactivation of a dormant historical coordinate in its original
Join--Delete block. It changes one live bit and leaves every physical
merger and the exact searchable upper hull intact. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.ChainTree

open JoinDelete Merger Finset

def revive (live : Point → Bool) (p q : Point) := if q = p then true else live q

theorem mark_revive (live : Point → Bool) (p : Point) (dead : live p = false) :
    markBit (revive live p) p = live := by
  funext q
  by_cases eq : q = p <;> simp [markBit,revive,eq,dead]

theorem level_revive (live : Point → Bool) (p : Point) (S : Finset Point) (dead : live p = false) :
    levelCredit (revive live p) S = levelCredit live S + (if p ∈ S ∧ p ∉ vertexFinset S then 8 else 0) := by
  have h := levelCredit_mark (revive live p) p S (by simp [revive])
  rw [mark_revive live p dead] at h
  omega

theorem leaf_revive (live : Point → Bool) (p : Point) (xs : List Point) :
    leafCredit (revive live p) xs ≤ leafCredit live xs := by
  have step (f : Point → Bool) (x : Point) (ys : List Point) :
      leafCredit f (x::ys) = leafCredit f ys + (if f x then 2 else 6) := by
    cases eq : f x <;> simp [leafCredit,liveCount,deadCount,eq] <;> ring
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [step,step]
    exact add_le_add ih (by by_cases eq : a=p <;> cases old : live a <;> simp [revive,eq,old])

/-- Charge only the nodes on the unique path containing the dormant point.
A checked Join contributes two levels, one of them the extractor. -/
theorem tree_revive {σ} (rep : σ → Inputs → LocatorTable → Prop) (t : Node σ) (valid : t.Valid rep)
    (live : Point → Bool) (p : Point) (dead : live p = false) :
    t.totalCredit (revive live p) ≤ t.totalCredit live +
      (if p ∈ t.store then 32*((t.height:ℤ)+1) else 0) := by
  induction t with
  | leaf L =>
    have lev := level_revive live p L.toFinset dead
    have leaf := leaf_revive live p L
    simp only [Node.totalCredit,Node.credit,Node.internalCredit,Node.store,Node.height,Nat.cast_zero,
      zero_add,mul_one]
    by_cases mem : p ∈ L.toFinset <;> by_cases vertex : p ∈ vertexFinset L.toFinset <;> simp_all <;> omega
  | fork a b m loc ia ib =>
    obtain ⟨va,vb,dis,_⟩ := valid
    specialize ia va
    specialize ib vb
    have sep := Finset.disjoint_left.mp dis
    have lev := level_revive live p (a.store ∪ b.store) dead
    simp only [Node.totalCredit,Node.credit,Node.internalCredit,Node.store,Node.height,Nat.cast_add,
      Nat.cast_one,Nat.cast_max,mem_union] at ia ib ⊢
    have h₁ : (a.height:ℤ) ≤ max (a.height:ℤ) b.height := le_max_left ..
    have h₂ : (b.height:ℤ) ≤ max (a.height:ℤ) b.height := le_max_right ..
    by_cases al : p ∈ a.store <;> by_cases br : p ∈ b.store
    · exact False.elim (sep al br)
    all_goals simp only [al,br,or_true,true_or,false_or,ite_true,ite_false] at ia ib ⊢
    all_goals try simp [mem_union,al,br] at lev
    all_goals (try split_ifs at lev) <;> omega

theorem revive_live {σ} (s : TraversalState σ) (live : Point → Bool) (p : Point) (resident : p ∈ s.store) :
    livePoints s (revive live p) = insert p (livePoints s live) := by
  ext q
  by_cases eq : q=p <;> simp [livePoints,revive,eq,resident]

theorem root_revive {σ} (s : TraversalState σ) (live : Point → Bool) (p : Point) (old : RootLive s live) :
    RootLive s (revive live p) := by
  intro q hq
  by_cases eq : q=p <;> simp [revive,eq,old q hq]

/-- A dormant resident changes the public set but leaves exactly the
same ordered vertices, hence the same breakpoints at every time. -/
theorem reactivate_ok {σ} (s : TraversalState σ) (live : Point → Bool) (p : Point)
    (resident : p ∈ s.store) (root : RootLive s live) (dead : live p = false)
    {rep : σ → Inputs → LocatorTable → Prop} (valid : s.tree.Valid rep) (φ : σ → ℕ) (C : ℕ)
    (idx : Index) (index : TreeRep idx (livePoints s live)) :
    let S := livePoints s live
    let next := revive live p
    p ∉ S ∧ RootLive s next ∧ livePoints s next = insert p S ∧
      UpperChain (insert p S) = UpperChain S ∧ TreeRep idx (insert p S) ∧
      s.account φ C next + 13*(hidden (insert p S):ℤ) ≤ s.account φ C live +
        13*(hidden S:ℤ) + 32*((C:ℤ)+1)*((s.tree.height:ℤ)+1)+13 := by
  let S := livePoints s live
  let next := revive live p
  have absent : p ∉ S := by simp [S,livePoints,dead]
  have after' := root_revive s live p root
  have set := revive_live s live p resident
  have chain := (root_chain s next after').symm.trans (root_chain s live root)
  rw [set] at chain
  have credit := tree_revive rep s.tree valid live p dead
  change p ∈ s.tree.store at resident
  rw [ite_eq_left resident] at credit
  have scaled := mul_le_mul_of_nonneg_left credit (by positivity : 0 ≤ (C:ℤ)+1)
  have hid : hidden (insert p S) ≤ hidden S+1 := by
    have old := chain_size S
    change UpperChain (insert p S) = UpperChain S at chain
    unfold hidden; rw [card_insert_of_notMem absent,chain]; omega
  have casted := Int.ofNat_le.mpr hid
  push_cast at casted
  refine ⟨absent,after',set,chain,?_,?_⟩
  · simpa only [TreeRep,chainRecords,chain] using index
  · unfold TraversalState.account
    change _ + 13*(hidden (insert p S):ℤ) ≤ _ + 13*(hidden S:ℤ)+_+13
    nlinarith

end DCH.Kinetic.ChainTree
