module

public import DCH.Kinetic.ChainUpdate
public import DCH.JoinDelete.CheckedSpace

/-! Attach the searchable upper chain to the recursively checked Join--Delete
tree. Deleting a visible vertex pays for its sorted replacement list from
the decrease in the number of hidden live vertices. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.ChainTree

open Merger JoinDelete Cslib.Algorithms.Lean

def hidden (S : Finset Point) := S.card - (UpperChain S).length

theorem chain_size (S : Finset Point) : (UpperChain S).length ≤ S.card := by
  rw [JoinDelete.chain_length]
  exact Finset.card_le_card (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))

theorem chain_hidden {S : Finset Point} {p : Point} (mem : p ∈ S) (invis : p ∉ UpperChain S) :
    UpperChain (S.erase p) = UpperChain S := by
  have eq := upperClosure_erase_of_not_vertex mem (fun h => invis (mem_upperChain.mpr h))
  have vertices : vertexFinset (S.erase p) = vertexFinset S := by
    ext q
    simp only [mem_vertexFinset,upperVertices,eq]
  simp only [UpperChain,vertices]

theorem hidden_delete {S : Finset Point} {p : Point} (mem : p ∈ S) :
    (newlyVisible S (S.erase p)).length + hidden (S.erase p) ≤ hidden S := by
  have size₁ := chain_size S
  have size₂ := chain_size (S.erase p)
  have count := Finset.card_erase_add_one mem
  by_cases hit : p ∈ UpperChain S
  · obtain ⟨l,r,src⟩ := List.append_of_mem hit
    have shape : UpperChain (S.erase p) = l++newlyVisible S (S.erase p)++r :=
      chain_splice (Finset.notMem_erase p S) (upperClosure_mono (Finset.erase_subset ..))
        (fun a ha ne => Finset.mem_erase.mpr ⟨ne,upperVertices_subset _ (mem_vertexFinset.mp ha)⟩) src
    have a := congrArg List.length src
    have b := congrArg List.length shape
    simp only [List.length_append,List.length_cons] at a b
    unfold hidden; omega
  · have eq := chain_hidden mem hit
    have empty : newlyVisible S (S.erase p) = [] := by simp [newlyVisible,eq]
    simp only [empty,List.length_nil,zero_add,hidden,eq]
    omega

def update (s : Index) (p : Point) (hit : Bool) (fresh : List Point) : TimeM ℕ Index :=
  if hit then replaceVisible s p fresh else ⟨s,1⟩

theorem update_ok {s : Index} {S : Finset Point} (rep : TreeRep s S) {p : Point} (mem : p ∈ S)
    (hit : Bool) (iffHit : hit = true ↔ p ∈ UpperChain S) :
    let z := update s p hit (newlyVisible S (S.erase p))
    TreeRep z.ret (S.erase p) ∧ z.time+13*hidden (S.erase p) ≤ 13*hidden S+164*logBudget S.card := by
  have count := hidden_delete mem
  have scale := Nat.mul_le_mul_left 13 count
  rw [Nat.mul_add] at scale
  have hsize := chain_size S
  have bound := log2_mono (hsize.trans (Nat.le_succ _))
  change (UpperChain S).length.log2 ≤ (S.card+1).log2 at bound
  have lg := Nat.log_le_clog 2 (S.card+1)
  rw [←Nat.log2_eq_log_two] at lg
  cases hit with
  | false =>
    have eq := chain_hidden mem (fun h => Bool.noConfusion (iffHit.mpr h))
    refine ⟨?_,?_⟩
    · change sequence s = chainRecords (S.erase p)
      simpa only [TreeRep,chainRecords,eq] using rep
    · change 1+13*hidden (S.erase p) ≤ _; unfold logBudget; omega
  | true =>
    obtain ⟨ok,cost⟩ := delete_index rep (iffHit.mp rfl)
    exact ⟨ok,by change (replaceVisible s p _).time + _ ≤ _; unfold logBudget; omega⟩

/-- One public deletion with the checked extractor and the upper-chain
index. The ledger includes all substantiated merger/tree work, the index
work, and the new geometric reserve. -/
theorem checked_delete_index {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (f : Form) (s : TraversalState σ) (valid : s.tree.Valid rep) (fit : f.Fits true s.tree)
    (live : Point → Bool) (root : RootLive s live) (ix : Index) (index : TreeRep ix (livePoints s live))
    (p : Point) (member : p ∈ livePoints s live) :
    let S := livePoints s live
    let next := markBit live p
    ∃ t hit out, DeleteRun ops f live s p t hit out ∧ t.tree.Valid rep ∧ f.Fits true t.tree ∧ RootLive t next ∧
      livePoints t next = S.erase p ∧ out = newlyVisible S (S.erase p) ∧ (hit = true ↔ p ∈ UpperChain S) ∧ t.store ⊆ s.store ∧
      let z := update ix p hit out
      TreeRep z.ret (S.erase p) ∧
      t.account φ C next + z.time + 13*(hidden (S.erase p) : ℤ) ≤
        s.account φ C live + 13*(hidden S : ℤ) + 4*((C:ℤ)+1) + 164*(logBudget S.card:ℤ) := by
  obtain ⟨t,hit,out,run,sv,sf,rt,eq,correct,rfl,subset,bound⟩ := checked_delete_subset hs f s valid fit live root p member
  obtain ⟨ir,work⟩ := update_ok index member hit correct
  refine ⟨t,hit,_,run,sv,sf,rt,eq,rfl,correct,subset,ir,?_⟩
  have casted := Int.ofNat_le.mpr work
  push_cast at casted
  linarith

end DCH.Kinetic.ChainTree
