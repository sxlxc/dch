module

public import DCH.JoinDelete.Reserve
import Mathlib.Tactic

/-! Creation and credit for a Join--Delete parent (§3.2). Each old
root has live visible vertices. Thus creation costs are bounded in
the *live* sizes even when its children contain many tombstones. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

theorem chain_length (S : Finset Point) : (UpperChain S).length = (vertexFinset S).card := by
  have nd : (UpperChain S).Nodup := (upperChain_increasing S).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [←upperChain_toFinset,List.toFinset_card_of_nodup nd]

theorem levelCredit_visible_live (live : Point → Bool) (S : Finset Point)
    (ok : ∀ q ∈ vertexFinset S, live q = true) :
    levelCredit live S ≤ 8*((S.filter fun q => live q = true).card : ℤ) := by
  have empty : (UpperChain S).filter (fun p => !live p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp [ok q (mem_vertexFinset.mpr (mem_upperChain.mp hq))]
  unfold levelCredit liveCount deadCount
  rw [empty]
  simp

/-- Construct both mergers above two old roots, before checking the
extractor. The sum of actual creation times and both new merger
potentials has a linear bound in the two pre-join live set sizes. -/
theorem create_join {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (a b : Node σ) (va : a.Valid rep) (vb : b.Valid rep) (dis : Disjoint a.store b.store)
    (live : Point → Bool) (ha : ∀ q ∈ vertexFinset a.store, live q = true)
    (hb : ∀ q ∈ vertexFinset b.store, live q = true) :
    let n := ((a.store ∪ b.store).filter (fun p => live p = true)).card
    ∃ m e lm le, ops.create (UpperChain a.store) (UpperChain b.store) m ∧
      ops.create (UpperChain (a.store ∪ b.store)) [] e ∧
      let child := Node.fork a b m.state lm
      let parent := Node.fork child (.leaf []) e.state le
      parent.Valid rep ∧ parent.store = a.store ∪ b.store ∧
      e.output = (UpperChain parent.store).map le.locate ∧
      m.time+φ m.state+e.time+φ e.state ≤ C*(2+2*n) ∧
      parent.credit live ≤ a.credit live+b.credit live+16*(n:ℤ) := by
  let I := inputsAt false a.store b.store
  have build (l r : Finset Point) :=
    hs.create_total (inputsAt false l r) (by simp [Inputs.Legal,inputsAt])
  obtain ⟨m,hm⟩ := build a.store b.store
  obtain ⟨lm,rm,_,cm,_⟩ := hs.create_correct I (by simp [I,Inputs.Legal,inputsAt]) _ hm
  let child := Node.fork a b m.state lm
  let U := a.store ∪ b.store
  have vc : child.Valid rep := ⟨va,vb,dis,rm⟩
  have sc : child.store = U := rfl
  let J := inputsAt false child.store ∅
  obtain ⟨e,he⟩ := build child.store ∅
  obtain ⟨le,re,out,ce,_⟩ := hs.create_correct J (by simp [J,Inputs.Legal,inputsAt]) _ he
  let parent := Node.fork child (.leaf []) e.state le
  have empty : (Node.leaf [] : Node σ).store = ∅ := rfl
  have Ueq : parent.store = U := by change child.store ∪ _ = _; rw [empty,union_empty,sc]
  have emptyChain : UpperChain ∅ = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    exact notMem_empty p (upperVertices_subset _ (mem_upperChain.mp hp))
  have vp : parent.Valid rep := ⟨vc,by simp [Node.Valid,emptyChain],by rw [empty]; simp,re⟩
  have av : vertexFinset a.store ⊆ a.store.filter (fun p => live p = true) :=
    fun _ hv => mem_filter.mpr ⟨upperVertices_subset _ (mem_vertexFinset.mp hv),ha _ hv⟩
  have bv : vertexFinset b.store ⊆ b.store.filter (fun p => live p = true) :=
    fun _ hv => mem_filter.mpr ⟨upperVertices_subset _ (mem_vertexFinset.mp hv),hb _ hv⟩
  have liveV : ∀ q ∈ vertexFinset U, live q = true := by
    intro q hq
    exact (mem_union.mp (vertices_union_subset _ _ hq)).elim (ha q) (hb q)
  have nA := card_le_card av
  have nB := card_le_card bv
  have nU := card_le_card (vertices_union_subset a.store b.store)
  have split : (U.filter fun p => live p = true).card =
      (a.store.filter fun p => live p = true).card+(b.store.filter fun p => live p = true).card := by
    rw [show U = _ from rfl (a := a.store ∪ b.store),filter_union,card_union_of_disjoint]
    exact dis.mono (filter_subset ..) (filter_subset ..)
  have sizes : (UpperChain a.store).length + (UpperChain b.store).length +
      (UpperChain U).length ≤ 2*(U.filter fun p => live p = true).card := by
    rw [chain_length,chain_length,chain_length,split]
    have hu := card_union_le (vertexFinset a.store) (vertexFinset b.store)
    change (vertexFinset U).card ≤ (vertexFinset a.store ∪ vertexFinset b.store).card at nU
    omega
  have deadLeaf : (Node.leaf [] : Node σ).credit live = 0 := by
    simp [Node.credit,levelCredit,liveCount,deadCount,emptyChain,leafCredit]
  have increase := levelCredit_visible_live live U liveV
  refine ⟨m,e,lm,le,hm,?_,vp,Ueq,?_,?_,?_⟩
  · simpa [inputsAt,sc,emptyChain] using he
  · change e.output = (UpperChain parent.store).map le.locate
    rw [Ueq]
    simpa only [J,inputsAt_visible,union_empty,sc] using out
  · change m.time+φ m.state ≤ C*(1+(UpperChain a.store).length+(UpperChain b.store).length) at cm
    change e.time+φ e.state ≤ C*(1+(UpperChain U).length+(UpperChain ∅).length) at ce
    rw [emptyChain] at ce
    have le := Nat.mul_le_mul_left C (show
      (1+(UpperChain a.store).length+(UpperChain b.store).length) + (1+(UpperChain U).length+0) ≤
      2+2*(U.filter (fun p => live p = true)).card by omega)
    rw [Nat.mul_add C (1+_+_) (1+_+0)] at le
    dsimp only [List.length_nil] at ce
    change _ ≤ C*(2+2*(U.filter (fun p => live p = true)).card)
    omega
  · change (a.credit live+b.credit live+levelCredit live U) + (Node.leaf [] : Node σ).credit live +
      levelCredit live (child.store ∪ (Node.leaf [] : Node σ).store) ≤ _
    rw [deadLeaf,empty,union_empty,sc]
    change _ ≤ a.credit live + b.credit live + 16*((U.filter (fun p => live p = true)).card : ℤ)
    omega

end DCH.JoinDelete
