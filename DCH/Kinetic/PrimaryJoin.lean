module

public import DCH.Kinetic.PrimaryIndex

/-! Bulk loading from the locators actually published by the outer merger
at Join. The geometry of the root is preserved by the extractor check. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.ChainTree

open Merger JoinDelete Cslib.Algorithms.Lean

/-- Retain the result of the second create call in the public Join
evaluation. Its output locators are available before extractor recreation. -/
inductive JoinReport {σ} (ops : Operations σ) (live : Point → Bool) (l r : Form)
    (a b : TraversalState σ) : TraversalState σ → CallResult σ → Prop
  | join (one : ops.create (UpperChain a.store) (UpperChain b.store) m)
      (two : ops.create (UpperChain (a.store ∪ b.store)) [] e)
      (check : CheckRun ops (l.join r) (CheckedRun.atForm ops live (.branch false l r))
        (joinRoot a b m e lm le) t) : JoinReport ops live l r a b t e

def reported {σ} (ops : Operations σ) (e : CallResult σ) := e.output.filterMap (ops.read e.state)

def loadReport {σ} (ops : Operations σ) (e : CallResult σ) : TimeM ℕ Index :=
  let z := build (links none (reported ops e) none).reverse
  ⟨z.1,z.2+6*e.output.length+1⟩

theorem reported_create {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (U : Finset Point) (e : CallResult σ) (called : ops.create (UpperChain U) [] e) :
    reported ops e = UpperChain U ∧ e.output.length = (UpperChain U).length := by
  let I : Inputs := ⟨UpperChain U,[]⟩
  have empty : UpperChain ∅ = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ hp =>
    Finset.notMem_empty _ (upperVertices_subset _ (mem_upperChain.mp hp)))
  have legal : I.Legal := by simp [Inputs.Legal,I,empty]
  have vis : I.visible = UpperChain U := by simp [Inputs.visible,Inputs.points,I]
  obtain ⟨loc,state,output,_,_⟩ := hs.create_correct I legal e called
  have read := (hs.locators _ _ _ state).2
  refine ⟨?_,by rw [output,List.length_map,vis]⟩
  unfold reported; rw [output,List.filterMap_map]
  calc
    _ = I.visible.filterMap some := List.filterMap_congr (fun p hp => read p hp)
    _ = UpperChain U := by simpa using vis

theorem loadReport_ok {σ} (ops : Operations σ) (e : CallResult σ) (S : Finset Point)
    (emitted : reported ops e = UpperChain S) (len : e.output.length = (UpperChain S).length) :
    TreeRep (loadReport ops e).ret S ∧ (loadReport ops e).time ≤ 14*S.card+2 := by
  obtain ⟨data,cost⟩ := build_ok (links none (reported ops e) none).reverse
  refine ⟨data.trans (by simp [emitted,chainRecords]),?_⟩
  have count := congrArg List.length (record_points S)
  simp only [List.length_map,List.length_reverse] at count
  rw [emitted] at cost
  change (build (chainRecords S)).2 ≤ 8*(chainRecords S).length+1 at cost
  rw [count] at cost
  change (build _).2+6*e.output.length+1 ≤ _
  rw [emitted,len]
  change (build (chainRecords S)).2 + 6*(UpperChain S).length+1 ≤ _
  have := chain_size S
  omega

theorem visible_union {σ} (a b : TraversalState σ) (live : Point → Bool)
    (ha : RootLive a live) (hb : RootLive b live) :
    UpperChain (a.store ∪ b.store) = UpperChain (livePoints a live ∪ livePoints b live) := by
  have va := congrArg List.toFinset (root_chain a live ha)
  have vb := congrArg List.toFinset (root_chain b live hb)
  simp only [upperChain_toFinset] at va vb
  calc
    _ = UpperChain (vertexFinset a.store ∪ vertexFinset b.store) := (child_hulls ..).symm
    _ = _ := by rw [va,vb,child_hulls]

theorem checked_join_index {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (l r : Form) (a b : TraversalState σ)
    (va : a.tree.Valid rep) (vb : b.tree.Valid rep) (fl : l.Fits true a.tree) (fr : r.Fits true b.tree)
    (dis : Disjoint a.store b.store) (live : Point → Bool) (ha : RootLive a live) (hb : RootLive b live) :
    let S := livePoints a live ∪ livePoints b live
    ∃ t e, JoinReport ops live l r a b t e ∧ t.tree.Valid rep ∧ (l.join r).Fits true t.tree ∧
      RootLive t live ∧ livePoints t live = S ∧ TreeRep (loadReport ops e).ret S ∧
      t.account φ C live + (loadReport ops e).time + 13*(hidden S : ℤ) ≤
        a.account φ C live + b.account φ C live + ((C:ℤ)+1)*(4+93*S.card) := by
  let S := livePoints a live ∪ livePoints b live
  have chain := visible_union a b live ha hb
  obtain ⟨t,run,valid,fit,rt,data,_,time⟩ := checked_join hs l r a b va vb fl fr dis live ha hb
  cases run with
  | @join m e lm le t one two check =>
    obtain ⟨records,len⟩ := reported_create hs _ e two
    rw [chain] at records len
    obtain ⟨index,load⟩ := loadReport_ok ops e S records len
    refine ⟨t,e,.join one two check,valid,fit,rt,data,index,?_⟩
    have reserve : hidden S ≤ S.card := Nat.sub_le ..
    have cash := Int.ofNat_le.mpr load
    have h := Int.ofNat_le.mpr reserve
    push_cast at cash
    change t.account φ C live ≤ a.account φ C live + b.account φ C live + ((C:ℤ)+1)*(2+66*S.card) at time
    change t.account φ C live+(loadReport ops e).time + 13*(hidden S:ℤ) ≤
      a.account φ C live + b.account φ C live+((C:ℤ)+1)*(4+93*S.card)
    nlinarith [Int.natCast_nonneg (C*S.card)]

/-- Between calls, include the complete index in addition to the stored
merger tree, including all MakeSet and extractor headers. -/
def indexSpace (s : Index) := s.elim 0 (fun t => records t.tree)

theorem index_space {s S} (rep : TreeRep s S) : indexSpace s ≤ 2*S.card := by
  have len := congrArg List.length (record_points S)
  simp only [List.length_map,List.length_reverse] at len
  cases s with
  | none => exact Nat.zero_le _
  | some t =>
    have b := (size_bounds t.tree).2
    change items t.tree = chainRecords S at rep
    rw [rep,len] at b
    have := chain_size S
    change records t.tree ≤ _
    omega

end DCH.Kinetic.ChainTree
