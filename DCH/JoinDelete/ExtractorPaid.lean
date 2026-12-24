module

public import DCH.JoinDelete.ExtractorActive
public import DCH.JoinDelete.PaidFork
import Mathlib.Tactic

/-! Recover the potential bound for the actual extractor decision and its
actual sequence of smaller-child executions. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open Merger ForkPath
open scoped Classical

theorem proper_settled {σ f logical φ C live} {ops : Operations σ} {a z}
    (spec : Spec ops logical φ C)
    (check : CheckRun ops (.branch true f .leaf) (Paid ops live f logical φ C) a z)
    (valid : a.tree.Valid logical) (fit : (Form.branch true f .leaf).Fits false a.tree)
    (after : z.tree.Valid logical) : Settled (.branch true f .leaf) logical φ C live a z := by
  cases check with
  | keep stable =>
    have settled : (Form.branch true f .leaf).Fits true a.tree := by
      cases eq : a.tree with
      | leaf => simp [eq,Form.Fits] at fit
      | fork l r m t =>
        rw [eq] at fit stable
        obtain ⟨left,right,required⟩ := fit
        obtain ⟨proper,leaf,visible,_⟩ := required rfl
        exact ⟨left,right,fun _ => ⟨proper,leaf,visible,fun _ => le_of_not_gt stable⟩⟩
    exact ⟨valid,settled,rfl,Finset.Subset.rfl,fun _ h _ => h,le_rfl,le_rfl⟩
  | @rebuild b ans s X cache table need batch call loc =>
    let V := vertexFinset (s.store∪X.toFinset)
    let I := inputsAt false b.store V
    have paid := batch.charges (fun _ _ _ _ one => one.2) valid.1 fit.1
    have legal : I.Legal := by simp [I,inputsAt,Inputs.Legal]
    obtain ⟨_,_,_,cost,_⟩ := spec.create_correct I legal ans call
    have vs : (UpperChain V).toFinset=V := by rw [show UpperChain V=UpperChain (s.store∪X.toFinset) from upperChain_vertices _,upperChain_toFinset]
    have new_ : logical ans.state (inputsAt false b.store (UpperChain V).toFinset) loc := after.2.2.2
    rw [vs] at new_
    exact settled_after_create s b X cache table valid fit need paid ans loc new_ cost

theorem project_check {σ f logical φ C live} {ops : Operations σ} {a z}
    (check : CheckRun ops (.branch true f .leaf) (Paid ops live f logical φ C) a z) :
    CheckRun ops (.branch true f .leaf) (CheckedRun.atForm ops live f) a z := by
  cases check with
  | keep stable => exact .keep stable
  | rebuild need batch call loc => exact .rebuild need (batch.mapStep fun _ _ _ _ one => one.1) call loc

end DCH.JoinDelete.Physical.ExtractorGate
