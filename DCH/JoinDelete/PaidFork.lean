module

public import DCH.JoinDelete.PaidPath
import Mathlib.Tactic

/-! The actual ordinary-fork execution satisfies the paper's amortized
merger and tombstone budgets if its smaller calls do. The proof charges
the precise sequence of physical raw calls in its guarded cleanup loop. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice
open ExtractorMove (Mem)
open scoped Classical

theorem project_paid_path {ops : Operations σ} {live l r logical φ C a p b L}
    (path : PathRun ops (Paid ops live l logical φ C) (Paid ops live r logical φ C) a p b L) :
    PathRun ops (CheckedRun.atForm ops live l) (CheckedRun.atForm ops live r) a p b L := by
  cases path with
  | leaf => exact .leaf ..
  | @up side c sibling cache loc p t u b L child ans called out report loc' =>
    apply PathRun.up (d:=side) _ called report loc'
    cases side <;> exact child.1

theorem flush_budget {step : PhysicalStep σ} {φ C live a b ps acc out v d g}
    (trace : CleanRun step live a ps acc b out v d g)
    (each : ∀ s p t L,step s p t L → s.Budget φ C t) : a.Budget φ C b := by
  induction trace with
  | nil => exact le_rfl
  | keep _ _ ih => exact ih
  | drop _ one _ _ ih₁ ih₂ => exact (each _ _ _ _ one).trans (ih₁.trans ih₂)

theorem paid_fork_runs {σ Q M} {ops : Operations σ} {d live rep cap logical φ C}
    (spec : Spec ops logical φ C) (native : Replace M ops d rep cap) (l r : Form)
    {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q (Paid ops live l logical φ C) (Paid ops live r logical φ C) d live rep cap m
      side c sibling time units cache loc v node childNode below dir pre post tag)
    (forest : Storage→TraversalState σ→Prop)
    (reopen : ∀ b k,Replaced rep d side sibling dir node pre post v ⟨forkAt side c sibling cache loc,time,units⟩ b k →
      forest (setField (setField k node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ h k b,Extends h k → forest h b → forest k b)
    (opened : OpenSites Q (Paid ops live l logical φ C) (Paid ops live r logical φ C) d live rep forest cap node pre post v)
    (room : ∀ (k : Mem) b,forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤cap)
    (meaning : ∀ h b,forest h b → b.tree.Valid logical ∧ (Form.branch false l r).Fits false b.tree)
    (valid : (forkAt side c sibling cache loc).Valid logical)
    (fit : (Form.branch false l r).Fits false (forkAt side c sibling cache loc)) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n b,(checked Q M (resume Q M)).Runs m n (clock b-clock a) cap ∧ clock a≤clock b ∧
      Paid ops live (.branch false l r) logical φ C a v.point b (newlyVisible a.store b.store) ∧
      Packet d n.heap (newlyVisible a.store b.store) (n.reg 0) ∧ n.reg 2=.ptr v.addr ∧ forest n.heap b ∧ Detached d n.heap v.point v.addr := by
  dsimp only
  let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
  let cert := RawFinished (.branch false l r) logical φ C live
  have raw := (resume_raw native opened).withCertificate (cert:=cert) (fun _ _ _ _ _ old new_ hit path =>
    raw_finished spec (meaning _ _ old.1).1 (meaning _ _ old.1).2 hit (meaning _ _ new_.1).1 path rfl)
  obtain ⟨n,b,go,mon,_,del,alive,packet,ret,rep',detached,t,visits,deaths,generated,⟨h,atT⟩,first,trace⟩ :=
    checked_with_history native site forest reopen extend_ cert raw l r (fun _ => cap) room
  have hit : v.point∈UpperChain a.store := by simp [a,TraversalState.store,forkAt_store,site.order]
  have initial := raw_finished spec valid fit hit (meaning h t atT).1 first rfl
  have credit := trace.flush_units (removalUnits (.branch false l r)) (fun _ _ _ _ h => h.2.energy)
  simp only [List.length_reverse,List.length_nil,Nat.cast_zero,sub_zero] at credit
  have cost := initial.energy
  have tail := flush_budget trace (fun _ _ _ _ h => h.2.budget)
  obtain ⟨well,shape⟩ := meaning n.heap b rep'
  have settled : (Form.branch false l r).Fits true b.tree := by
    cases shape_ : b.tree with
    | leaf => simp [shape_,Form.Fits] at shape
    | fork x y cache loc => simpa [shape_,Form.Fits,Form.RootOK] using shape
  have step : CheckedRun.atForm ops live (.branch false l r) a v.point b (newlyVisible a.store b.store) :=
    .finish (project_paid_path first) (trace.mapStep (fun _ _ _ _ h => project_paid_path h.1))
      (.keep (by cases b.tree <;> simp [Form.Needs]))
  refine ⟨n,b,go.mono le_rfl (max_le le_rfl le_rfl),mon,⟨step,well,settled,⟨hit,del,alive⟩,rfl,
    initial.budget.trans tail,?_⟩,packet,ret,rep',detached⟩
  change b.fullEnergy live+(newlyVisible a.store b.store).length+removalUnits (.branch false l r)≤a.fullEnergy live
  change b.fullEnergy live+(newlyVisible a.store b.store).length+_≤_ at credit
  omega

end DCH.JoinDelete.Physical.ForkPath
