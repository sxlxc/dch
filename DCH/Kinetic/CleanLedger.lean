module

public import DCH.Kinetic.CleanCredit

/-! The local accounting inequality for bottom-up normalization. Both child
bounds prepay a scan of the child's new list. The fresh output scan is
paid by the current node's decrease in level credit and its old list. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.CleanBlock

open JoinDelete Merger

def bare {σ} (n : Node σ) : TraversalState σ := ⟨n,0,0⟩

@[simp] theorem bare_store {σ} (t : Node σ) : (bare t).store = t.store := rfl

def budget {σ} (ops : Operations σ) (C : ℕ) (n : Node σ) : ℤ :=
  4*((C:ℤ)+1)*(n.nodes+n.entries) + n.cacheSpace ops

def paid {σ} (φ : σ → ℕ) (C : ℕ) (t : TraversalState σ) : ℤ :=
  t.account φ C allLive + ((C:ℤ)+1)*(UpperChain t.store).length

def filteredLeaf {σ} (live : Point → Bool) (xs : List Point) : TraversalState σ :=
  ⟨.leaf (xs.filter live),3*xs.length+1,0⟩

theorem leaf_budget {σ} (ops : Operations σ) (φ : σ → ℕ) (C : ℕ) (live : Point → Bool)
    (xs : List Point) (valid : xs = UpperChain xs.toFinset) :
    paid φ C (filteredLeaf live xs) ≤ (bare (.leaf xs)).account φ C live + budget ops C (.leaf xs) := by
  let new := remaining live xs.toFinset
  have level := reserve_leaf live xs.toFinset
  have leaf := leaf_reserve live xs
  have original : (UpperChain xs.toFinset).length = xs.length := congrArg List.length valid.symm
  change levelCredit allLive new + ((UpperChain new).length:ℤ) ≤ _ at level
  rw [original] at level
  have s := mul_le_mul_of_nonneg_left (add_le_add level leaf) (show 0 ≤ (C:ℤ)+1 by positivity)
  unfold paid TraversalState.account budget
  simp only [bare,filteredLeaf,TraversalState.store,Node.store,Node.potential,Node.totalCredit,Node.credit,
    Node.internalCredit,Node.nodes,Node.entries,Node.cacheSpace,filter_contents,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,zero_add]
  change _ + ((C:ℤ)+1)*((UpperChain new).length:ℤ) ≤ _
  nlinarith [Int.natCast_nonneg (C*xs.length)]

def treeState {σ} (a b : TraversalState σ) (m : σ) (loc : LocatorTable) (time units : ℕ) : TraversalState σ :=
  ⟨.fork a.tree b.tree m loc,a.mergerTime+b.mergerTime+time,a.mergerUnits+b.mergerUnits+units⟩

theorem fork_account {σ} (φ : σ → ℕ) (C : ℕ) (a b : TraversalState σ) (m loc time units)
    (live : Point → Bool) :
    (treeState a b m loc time units).account φ C live =
    a.account φ C live + b.account φ C live + time + φ m + units +
      ((C:ℤ)+1)*4*levelCredit live (a.store ∪ b.store) := by
  simp only [treeState,TraversalState.account,Node.potential,Node.totalCredit,Node.credit,Node.internalCredit,
    TraversalState.store,Nat.cast_add]
  ring

theorem fork_budget {σ} (ops : Operations σ) (C : ℕ) (a b : Node σ) (m loc) :
    budget ops C (.fork a b m loc) = budget ops C a + budget ops C b +
      4*((C:ℤ)+1)*(1+(UpperChain (a.store ∪ b.store)).length)+ops.space m := by
  simp only [budget,Node.nodes,Node.entries,Node.cacheSpace,Nat.cast_add,Nat.cast_one,chain_length]
  ring

def freshFork {σ} (ops : Operations σ) (old : σ) (a b : TraversalState σ) (ans : CallResult σ) (loc : LocatorTable) :=
  treeState a b ans.state loc (ans.time+ops.space old+2*ans.output.length) (2+(UpperChain a.store).length+(UpperChain b.store).length)

theorem fork_bound {σ} (ops : Operations σ) (φ : σ → ℕ) (C : ℕ) (live : Point → Bool)
    (a b : Node σ) (m loc) (A B : TraversalState σ) (ans : CallResult σ) (loc')
    (as : A.store = remaining live a.store) (bs : B.store = remaining live b.store)
    (ac : paid φ C A ≤ (bare a).account φ C live + budget ops C a)
    (bc : paid φ C B ≤ (bare b).account φ C live + budget ops C b)
    (out : ans.output.length = (UpperChain (A.store ∪ B.store)).length)
    (call : ans.time+φ ans.state ≤ C*(1+(UpperChain A.store).length+(UpperChain B.store).length)) :
    paid φ C (freshFork ops m A B ans loc') ≤
      (bare (.fork a b m loc)).account φ C live + budget ops C (.fork a b m loc) := by
  let U := a.store ∪ b.store
  let V := A.store ∪ B.store
  have both : V = remaining live U := by simp [U,V,as,bs,remaining,Finset.filter_union]
  have present : (freshFork ops m A B ans loc').store = V := rfl
  have reserve := reserve_level live U
  rw [←both] at reserve
  have av := mul_le_mul_of_nonneg_left reserve (by positivity : 0 ≤ (C:ℤ)+1)
  have mc := Int.ofNat_le.mpr call
  push_cast at mc
  have costOld := fork_account φ C (bare a) (bare b) m loc 0 0 live
  change (bare (.fork a b m loc)).account φ C live = _ at costOld
  unfold paid at ac bc ⊢
  rw [costOld,fork_budget,present]
  unfold freshFork
  rw [fork_account]
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,add_zero] at *
  dsimp only [V,U] at av ⊢
  simp only [bare_store,out,Nat.cast_mul,Nat.cast_ofNat]
  have nonneg : 0 ≤ (C:ℤ)*(UpperChain (A.store ∪ B.store)).length := by positivity
  nlinarith [Int.natCast_nonneg (φ m),Int.natCast_nonneg ((UpperChain (a.store ∪ b.store)).length),
    mul_nonneg (Int.natCast_nonneg C) (Int.natCast_nonneg ((UpperChain (a.store ∪ b.store)).length))]

end DCH.Kinetic.CleanBlock
