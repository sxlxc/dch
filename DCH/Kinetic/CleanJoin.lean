module

public import DCH.Kinetic.CleanBlock

/-! Join using only the public disjoint-live-set premise. Both old inputs
may contain hidden historical copies of coordinates in the other input.
Normalization reclaims these copies before the two checked roots are joined. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.CleanBlock

open JoinDelete Merger ChainTree

inductive UnionRun {σ} (ops : Operations σ) (la lb : Point → Bool) (f g : Form)
    (a b : Node σ) : TraversalState σ → CallResult σ → Prop
  | join (one : Run ops la f a A) (two : Run ops lb g b B)
      (merged : JoinReport ops allLive f g A.state B.state t e) :
      UnionRun ops la lb f g a b t e

theorem full_join {σ ops rep φ C f g n m} (hs : Spec (σ := σ) ops rep φ C)
    (a b : Node σ) (va : a.Valid rep) (vb : b.Valid rep) (fa : f.Fits true a) (fb : g.Fits true b)
    (ga : Generated f n) (gb : Generated g m) (ca : a.store.card ≤ n) (cb : b.store.card ≤ m)
    (la lb : Point → Bool)
    (dis : Disjoint (remaining la a.store) (remaining lb b.store)) :
    let S := remaining la a.store ∪ remaining lb b.store
    ∃ t e, UnionRun ops la lb f g a b t e ∧ t.tree.Valid rep ∧ (f.join g).Fits true t.tree ∧
      t.store = S ∧ t.store.card ≤ n+m ∧ TreeRep (loadReport ops e).ret S ∧
      t.account φ C allLive + (loadReport ops e).time + 13*(hidden S:ℤ) ≤
        (bare a).account φ C la + (bare b).account φ C lb + ((C:ℤ)+1)*(4+148*(n+m:ℕ)) := by
  let S := remaining la a.store ∪ remaining lb b.store
  obtain ⟨A,runA,av,af,aset,_,ac⟩ := normalize hs la f a va fa
  obtain ⟨B,runB,bv,bf,bset,_,bc⟩ := normalize hs lb g b vb fb
  have apart : Disjoint A.state.store B.state.store := by rw [aset,bset]; exact dis
  have alive (x : TraversalState σ) : RootLive x allLive := fun _ _ => rfl
  have unchanged (x : TraversalState σ) : livePoints x allLive = x.store := by simp [livePoints,allLive]
  obtain ⟨t,e,j,ok,fit,_,data,tree,bound⟩ :=
    checked_join_index hs f g A.state B.state av bv af bf apart allLive (alive _) (alive _)
  rw [unchanged,unchanged,unchanged,aset,bset] at data
  rw [unchanged,unchanged,aset,bset] at tree bound
  have nl : S.card ≤ n+m := (Finset.card_union_le ..).trans
    (Nat.add_le_add ((Finset.card_filter_le ..).trans ca) ((Finset.card_filter_le ..).trans cb))
  have ab := budget_linear hs ga a va fa ca
  have bb := budget_linear hs gb b vb fb cb
  have posA : 0 ≤ ((C:ℤ)+1)*((UpperChain A.state.store).length:ℤ) := by positivity
  have posB : 0 ≤ ((C:ℤ)+1)*((UpperChain B.state.store).length:ℤ) := by positivity
  unfold paid at ac bc
  have card := Int.ofNat_le.mpr nl
  push_cast at card
  have money := mul_le_mul_of_nonneg_left card (show 0 ≤ 93*((C:ℤ)+1) by positivity)
  refine ⟨t,e,.join runA runB j,ok,fit,data,data ▸ nl,tree,?_⟩
  change t.account φ C allLive+(loadReport ops e).time+13*(hidden S:ℤ) ≤ _ at bound ⊢
  push_cast
  change _ ≤ _ + _ + ((C:ℤ)+1)*(4+93*(S.card:ℤ)) at bound
  nlinarith

end DCH.Kinetic.CleanBlock
