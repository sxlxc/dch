module
public import DCH.Unified.Merger.TwoPhaseEngine.Stage2Input
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open TaggedLane ColumnRay MergerBands RetireQueue SideQueue Opening

theorem Stage2Input.preparePatch_runs (e : Stage2Input τ scan) (legal : J.Legal) :
    let start := taggedStart e.toEngineInput
    let peak := e.state.size + C_col_space*(3+xs.length)
    let dead := ((stream true e.rows).flatMap SiteData.ids).toFinset
    ∃ (t : Opening.Mem) (y : State) (ys : List SiteData), ∃ m gone table h o q k,
      let out := Banks.store t.reg y.reg y.heap
      (preparePatchRoutine b).Runs start out k peak ∧
      WideAudit (preparePatchRoutine b) start out k peak ∧
      ReleasesAll (prepareRows b) (routeStart e.toEngineInput) t (fixedCost+4670)
        e.state.size (gone ∪ dead) ∧
      Split y.heap o t.heap ∧ Padded y scan.patch.rows q o ∧
      Split t.heap h (e.ext ∪ f) ∧ SpineFront.SurvivingCutPins scan.data y.heap ∧
       h.keys = (ys.flatMap SiteData.ids).toFinset ∧
      (ys.flatMap SiteData.ids).Nodup ∧ Worklist t.heap ys ∧
      Batch t.heap table 32 ((stream false e.rows).map reset) ys m gone ∧
      k + reserve (2+xs.length) q + archiveReserve ys ≤
        archiveReserve e.toSlab.sites + surcharge m + fixedCost + 4673 +
          TaggedBuild.rate*(3+xs.length) ∧
      ∃ hist, List.Forall₂ (HistoricalRow τ e.view (scan.x.family τ (!b)))
        e.w.faces.part.live.bands hist ∧ stream false hist = ys ∧
        stream true hist = (stream true e.rows).map reset := by
  intro start peak dead
  obtain ⟨t,y,ys,m,gone,table,h,o,q,k,run,log,release,sp,tree,part,more⟩ :=
    e.toEngineInput.prepareTagged_runs (e.lanes b).1 (e.lanes b).2.1 legal
  have sub : CertRefine.Seed.Contains e.ext y.heap :=
    fun _ _ rd => included sp.eq sp.sep _ _ (included part.eq part.sep _ _ (e.caller.read rd))
  refine ⟨t,y,ys,m,gone,table,h,o,q,k,run,log,release,sp,tree,e.caller.eq ▸ part,?_,more⟩
  intro d c mc
  obtain ⟨⟨l,r⟩,a,b,br,⟨u,v,lu,lv,ua,vb⟩,row,lk,fields⟩ := e.pins d c mc
  exact ⟨⟨sub _ _ l,sub _ _ r⟩,a,b,br,⟨u,v,sub _ _ lu,sub _ _ lv,ua,vb⟩,
    row,sub _ _ lk,fields⟩

end DCH.Unified.Merger.TwoPhaseEngine
