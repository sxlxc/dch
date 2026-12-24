module

public import DCH.JoinDelete.RootAmortized
import Mathlib.Tactic

/-! Leaves discharge the paid child interface without any recursive
assumption. The physical call removes its unique ordered occurrence and
increments the actual occurrence-unit counter by one. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open Merger PointerMachine FingerTree.Code Merger.Physical SourceSplice
open scoped Classical

private theorem leaf_cost {σ} (logical : σ→Inputs→LocatorTable→Prop) (φ : σ→ℕ) (C : ℕ)
    (live : Point→Bool) (A B : List Point) (p : Point) (time units : ℕ)
    (valid : A++p::B=UpperChain (A++p::B).toFinset) :
    let a : TraversalState σ := ⟨.leaf (A++p::B),time,units⟩
    let b : TraversalState σ := ⟨.leaf (A++B),time,units+1⟩
    clock a≤clock b ∧ Finished .leaf logical φ C live a p b [] := by
  have ⟨del,canonical⟩ := LeafRemove.erase_geometry A B p live valid
  have hit : p∈UpperChain (A++p::B).toFinset := by rw [←valid];simp
  have empty : newlyVisible (A++p::B).toFinset (A++B).toFinset=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq yes
    exact (of_decide_eq_true yes) (valid ▸ List.mem_toFinset.mp (del.subset (upperVertices_subset _ (mem_upperChain.mp hq))))
  have delta := levelCredit_remove del hit
  rw [empty] at delta
  simp only [liveCount,deadCount,List.filter_nil,List.length_nil,Nat.cast_zero,mul_zero,add_zero] at delta
  have leaf : leafCredit live (A++B)+2≤leafCredit live (A++p::B) := by
    cases h : live p <;> simp [leafCredit,liveCount,deadCount,h] <;> omega
  refine ⟨by simp [clock,unitCost,Nat.mul_add],canonical,True.intro,⟨hit,del,?_⟩,empty.symm,?_,?_⟩
  · change ∀ q∈newlyVisible (A++p::B).toFinset (A++B).toFinset,_;rw [empty];simp
  · simp [TraversalState.Budget,Node.potential,Nat.mul_add]
  · simp only [TraversalState.fullEnergy,Node.totalCredit,Node.internalCredit,Node.credit,removalUnits,
      Form.proper,Bool.false_eq_true,ite_false,mul_zero,add_zero,List.length_nil,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    omega

theorem paid_leaf_of_run {σ} {ops : Operations σ} {logical φ C live a b p L}
    (valid : a.tree.Valid logical) (step : CheckedRun.atForm ops live .leaf a p b L) :
    clock a≤clock b ∧ Finished .leaf logical φ C live a p b L := by
  cases step with
  | finish path flush check =>
    cases path with
    | leaf A B p time units =>
      generalize eq : L.reverse=out at flush
      cases flush
      cases check with
      | keep =>
        have output : L=[] := by simpa using eq
        subst L
        exact leaf_cost logical φ C live A B p time units valid
    | @up side c sibling m loc p time units t L child ans replaced R readout loc' =>
      cases side <;> contradiction

theorem paid_leaf_descent {σ} {ops : Operations σ} {d live rep cap h a p node slot parent dir cache I loc logical φ C}
    (valid : a.tree.Valid logical)
    (call : Descent leaf (CheckedRun.atForm ops live .leaf) d live rep cap h a p node slot parent dir cache I loc) :
    Descent leaf (Paid ops live .leaf logical φ C) d live rep cap h a p node slot parent dir cache I loc := by
  intro m heap base root pivot vis size
  obtain ⟨n,b,go,mon,step,rest⟩ := call m heap base root pivot vis size
  exact ⟨n,b,go,mon,⟨step,(paid_leaf_of_run valid step).2⟩,rest⟩

theorem charged_leaf_call {σ} {ops : Operations σ} {d live a p h node slot cap logical φ C}
    (valid : a.tree.Valid logical) (root : RootDelete.RootCall leaf ops .leaf live d a p h node slot cap) :
    RootDelete.RootCall leaf ops .leaf live d a p h node slot cap (RootDelete.Charge .leaf logical φ C live a p) := by
  intro m heap size base header shell
  obtain ⟨n,b,go,step,del,alive,packet,ret,detached,_⟩ := root m heap size base header shell
  exact ⟨n,b,go,step,del,alive,packet,ret,detached,paid_leaf_of_run valid step⟩

end DCH.JoinDelete.Physical.ForkPath
