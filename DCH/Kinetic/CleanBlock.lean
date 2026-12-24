module

public import DCH.Kinetic.CleanLedger

/-! Rebuild checked Join--Delete trees on their live coordinates before
joining. The children publish their actual ordered outputs. At each parent
a fresh merger is created and its extractor check is executed immediately.
An old tree with historical tombstones can therefore be combined with a
tree containing later insertions at exactly the same coordinates. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.CleanBlock

open JoinDelete Merger Finset

structure Output (σ : Type) where
  state : TraversalState σ
  chain : List Point

inductive Run {σ} (ops : Operations σ) (live : Point → Bool) : Form → Node σ → Output σ → Prop
  | leaf (xs : List Point) :
      Run ops live .leaf (.leaf xs) ⟨filteredLeaf live xs,xs.filter live⟩
  | branch (left : Run ops live l a A) (right : Run ops live r b B)
      (make : ops.create A.chain B.chain ans)
      (settle : CheckRun ops (.branch flag l r) (CheckedRun.atForm ops allLive l)
        (freshFork ops old A.state B.state ans loc) z) :
      Run ops live (.branch flag l r) (.fork a b old oldLoc) ⟨z,ChainTree.reported ops ans⟩

theorem normalized_fit {σ} {flag l r} {a b : Node σ} {m loc} {A B : TraversalState σ}
    (fit : (Form.branch flag l r).Fits true (.fork a b m loc))
    (left : l.Fits true A.tree) (right : r.Fits true B.tree)
    (sa : A.store ⊆ a.store) (sb : B.store ⊆ b.store) (ans : CallResult σ) (loc') :
    (Form.branch flag l r).Fits false (.fork A.tree B.tree ans.state loc') := by
  refine ⟨left,right,fun on => ?_⟩
  obtain ⟨proper,leaf,exposed,_⟩ := fit.2.2 on
  refine ⟨left.proper.trans (fit.1.proper.symm.trans proper),right.proper.trans (fit.2.1.proper.symm.trans leaf),
    ?_,by simp⟩
  intro q hq
  exact visible_in_child (union_subset_union sa sb) (mem_union_right _ hq) (exposed (sb hq))

theorem decode {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (I : Inputs) (e : CallResult σ)
    (ok : I.Legal) (run : ops.create I.left I.right e) :
    ∃ loc, rep e.state I loc ∧ ChainTree.reported ops e = I.visible ∧ e.output.length = I.visible.length ∧
      e.time+φ e.state ≤ C*(1+I.left.length+I.right.length) := by
  obtain ⟨loc,state,ids,time,_⟩ := hs.create_correct I ok e run
  have read := (hs.locators _ _ _ state).2
  refine ⟨loc,state,?_,by simp [ids],time⟩
  unfold ChainTree.reported
  rw [ids,List.filterMap_map]
  exact (List.filterMap_congr (fun p hp => read p hp)).trans (List.filterMap_some ..)

theorem normalize {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (live : Point → Bool)
    (f : Form) (t : Node σ) (valid : t.Valid rep) (fit : f.Fits true t) :
    ∃ o : Output σ, Run ops live f t o ∧ o.state.tree.Valid rep ∧ f.Fits true o.state.tree ∧
      o.state.store = remaining live t.store ∧ o.chain = UpperChain o.state.store ∧
      paid φ C o.state ≤ (bare t).account φ C live + budget ops C t := by
  induction f generalizing t with
  | leaf =>
    cases t with
    | fork => contradiction
    | leaf xs =>
      refine ⟨⟨_,_⟩,.leaf xs,filter_chain live xs valid,trivial,filter_contents live xs,filter_chain live xs valid,
        leaf_budget ops φ C live xs valid⟩
  | branch flag l r il ir =>
    cases t with
    | leaf => contradiction
    | fork a b m ml =>
      obtain ⟨va,vb,dis,_⟩ := valid
      obtain ⟨A,runA,av,af,aset,chainA,ac⟩ := il a va fit.1
      obtain ⟨B,runB,bv,bf,bset,chainB,bc⟩ := ir b vb fit.2.1
      let U := A.state.store ∪ B.state.store
      let I := inputsAt false A.state.store B.state.store
      have legal : I.Legal := by simp [I,inputsAt,Inputs.Legal]
      obtain ⟨ans,call⟩ := hs.create_total I legal
      obtain ⟨loc,state,emit,len,work⟩ := decode hs I ans legal call
      have vis : I.visible = UpperChain U := inputsAt_visible false _ _
      rw [vis] at emit len
      have sa : A.state.store ⊆ a.store := aset ▸ filter_subset ..
      have sb : B.state.store ⊆ b.store := bset ▸ filter_subset ..
      let s := freshFork ops m A.state B.state ans loc
      have validNow : s.tree.Valid rep := ⟨av,bv,dis.mono sa sb,state⟩
      have fitNow : (Form.branch flag l r).Fits false s.tree := normalized_fit fit af bf sa sb ans loc
      obtain ⟨z,checked,res⟩ := check_branch hs flag (checked_traversal hs allLive l) s validNow fitNow
      have setZ : z.store = U := res.sub.antisymm (fun q hq => res.keep q hq rfl)
      have before := fork_bound ops φ C live a b m ml A.state B.state ans loc aset bset ac bc len work
      have post := account_le res.budget res.energy
      have chainZ := res.chain
      refine ⟨⟨z,_⟩,.branch runA runB (by rw [chainA,chainB]; exact call) checked,res.valid,res.fits,?_,
        emit.trans chainZ.symm,?_⟩
      · rw [setZ]
        simp [U,aset,bset,Node.store,remaining,filter_union]
      · unfold paid
        rw [chainZ]
        exact (add_le_add_left post _).trans before

/-- At each block boundary the summand covering the old lists and caches
is linear in the historical singleton count. -/
theorem budget_linear {σ ops rep φ C f n} (hs : Spec (σ := σ) ops rep φ C)
    (gen : Generated f n) (t : Node σ) (valid : t.Valid rep) (fit : f.Fits true t) (cap : t.store.card ≤ n) :
    budget ops C t ≤ 55*((C:ℤ)+1)*n := by
  obtain ⟨nodes,entries⟩ := generated_entries gen t rep valid fit
  have core : t.nodes+t.entries ≤ 11*n := by omega
  have cache := checked_space hs gen t valid fit cap
  have a := Int.ofNat_le.mpr core
  have b := Int.ofNat_le.mpr cache
  push_cast at a b
  have pay := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 4*((C:ℤ)+1))
  unfold budget
  linarith [Int.natCast_nonneg t.nodes,Int.natCast_nonneg t.entries]

end DCH.Kinetic.CleanBlock
