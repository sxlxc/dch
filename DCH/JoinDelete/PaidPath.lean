module

public import DCH.JoinDelete.RootCalls
import Mathlib.Tactic

/-! Charge the actual child call and public Replace returned by a native
fork. The potential inequalities follow for their particular response and
surviving packet. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open Merger Finset
open scoped Classical

def Paid (ops : Operations σ) (live : Point→Bool) (f : Form) (logical : σ→Inputs→LocatorTable→Prop)
    (φ : σ→ℕ) (C : ℕ) : PhysicalStep σ := fun a p b L =>
  CheckedRun.atForm ops live f a p b L ∧ Finished f logical φ C live a p b L

private theorem priced_up {σ} {ops : Operations σ} {logical φ C live l r}
    (spec : Spec ops logical φ C) (side check : Bool) (c sibling : Node σ) (cache loc time units)
    (u : TraversalState σ) (p : Point) (L : List Point) (ans : CallResult σ) (loc' : LocatorTable)
    (valid : (forkAt side c sibling cache loc).Valid logical)
    (fit : (Form.branch check l r).Fits false (forkAt side c sibling cache loc))
    (valid' : (forkAt side u.tree sibling ans.state loc').Valid logical)
    (hit : p∈UpperChain (c.store∪sibling.store))
    (child : Finished (Form.side side l r) logical φ C live ⟨c,time,units⟩ p u L)
    (replaced : ops.replace cache side (loc.locate p) L ans)
    (size : ans.output.length=(newlyVisible (c.store∪sibling.store) (u.store∪sibling.store)).length) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    let b : TraversalState σ := ⟨forkAt side u.tree sibling ans.state loc',u.mergerTime+ans.time,
      u.mergerUnits+(1+L.length+ans.output.length)⟩
    RawFinished (.branch check l r) logical φ C live a p b (newlyVisible a.store b.store) := by
  obtain ⟨_,_,dis,merger⟩ := (forkAt_valid ..).mp valid
  have own := upperVertices_subset _ (mem_upperChain.mp child.clean.visible)
  have shr : Removal live c.store u.store p := child.clean.removal
  obtain ⟨legal,_⟩ := shr.legal_call side hit own
  have childReport : L=newlyVisible c.store u.store := child.report
  rw [←childReport] at legal
  obtain ⟨_,_,_,_,cost,_⟩ := spec.replace_correct _ _ _ merger _ _ _ legal _ replaced
  let report := newlyVisible (c.store∪sibling.store) (u.store∪sibling.store)
  have change := shr.union (disjoint_left.mp dis own)
  have energy := child.energy
  have budget := child.budget
  have delta := levelCredit_remove change hit
  have k := removalUnits_ge (Form.side side l r)
  have counts := count_partition live report
  dsimp only
  refine ⟨valid',Form.after_side fit child.fits shr.subset,by simpa only [TraversalState.store,forkAt_store] using change,rfl,?_,?_⟩
  · simp only [TraversalState.Budget,forkAt_potential,Nat.mul_add] at *
    omega
  · simp only [TraversalState.fullEnergy,forkAt_totalCredit,TraversalState.store,forkAt_store,Nat.cast_add,Nat.cast_one,size] at *
    change levelCredit live (u.tree.store∪sibling.store)+4*liveCount live report+4=
      levelCredit live (c.store∪sibling.store)+4*deadCount live report at delta
    change _+liveCount live report+17≤_+17*deadCount live report
    have positive : 0≤liveCount live report := Int.natCast_nonneg _
    dsimp only [report,TraversalState.store] at *
    omega

theorem raw_finished {σ} {ops : Operations σ} {logical φ C live l r check}
    (spec : Spec ops logical φ C) {a b : TraversalState σ} {p R}
    (valid : a.tree.Valid logical) (fit : (Form.branch check l r).Fits false a.tree)
    (hit : p∈UpperChain a.store) (valid' : b.tree.Valid logical)
    (path : PathRun ops (Paid ops live l logical φ C) (Paid ops live r logical φ C) a p b R)
    (report : R=newlyVisible a.store b.store) :
    RawFinished (.branch check l r) logical φ C live a p b R := by
  cases path with
  | leaf => contradiction
  | @up d c sibling m loc _ time units u L child ans replaced R readout loc' =>
    have done_ : Finished (Form.side d l r) logical φ C live ⟨c,time,units⟩ p u L := by
      cases d <;> exact child.2
    have len := congrArg List.length readout
    simp only [List.length_map] at len
    rw [report] at len ⊢
    exact priced_up spec d check c sibling m loc time units u p L ans loc' valid fit valid'
      (by simpa only [TraversalState.store,forkAt_store] using hit) done_ replaced
      (by simpa only [TraversalState.store,forkAt_store] using len)

end DCH.JoinDelete.Physical.ForkPath
