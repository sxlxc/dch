module
public import DCH.Unified.Merger.TwoPhaseEngine.Pass
public import DCH.Unified.Merger.TwoPhaseEngine.Spine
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
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open Opening RetireQueue SideQueue Exchange

/-- The physical preparation and the semantic plan share the same guards,
the same input order and one segment per row. The surcharge for opening
is explicit. The plan's traversal is a semantic work bound. -/
theorem EngineInput.preparation_plan (e : EngineInput τ (ofScan scan)) :
    let a := e.toSlab
    let start := routeStart e
    let dead := ((stream true a.rows).flatMap SiteData.ids).toFinset
    ∃ plan : a.window.Plan 125, ∃ t h ys m gone hist blocks,
      (prepareRows b).Runs start t (fixedCost+4670) start.size ∧
      ReleasesAll (prepareRows b) start t (fixedCost+4670) start.size (gone ∪ dead) ∧
      Split t.heap h e.frame ∧ h.keys = (ys.flatMap SiteData.ids).toFinset ∧
      (ys.flatMap SiteData.ids).Nodup ∧ Worklist t.heap ys ∧
      stream false hist = ys ∧ stream true hist = (stream true a.rows).map reset ∧
      List.Forall₂ (HistoricalRow τ a.view (scan.x.family τ (!b))) a.w.faces.part.live.bands hist ∧
      (JoinedColors a.w.faces.part.live (a.sites.map reset) →
        OpeningHistory τ a.w.faces.part.live (hist.map Prod.snd)) ∧
      blocks.flatten = plan.raw ∧
      List.Forall₂ (Segment τ a.view (scan.x.family τ (!b))
        (storedRows (UpperChain ((painted τ J G).side (!b)).toFinset) rfl)
        (sharpWindows ((painted τ J G).side (!b)).toFinset
          (discretize ((painted τ J G).side b).toFinset (scan.x.family τ b)))
        (scan.x.family τ b) ((painted τ I K).side b).toFinset) hist blocks ∧
      (∀ sta edit, List.Forall₂ (History.Corresponds τ) (inside plan.forward) sta →
        List.Forall₂ (History.Corresponds τ) (outside plan.reverse) edit →
        ∃! spine, Weaves plan.reverse sta edit spine) ∧
      plan.traversal + plan.publication + (386*plan.raw.length+13) + 388*plan.bank +
        archiveReserve ys ≤ 388*a.window.oldPotential 125 + archiveReserve a.sites +
          C_tp*(1+xs.length) + surcharge m := by
  intro a start dead
  obtain ⟨t,ys,m,gone,table,h,go,aud,sp,keys,nd,work,_,cost,hist,al,fw,bw,colors⟩ := e.prepared
  obtain ⟨plan,_,_,_,price⟩ := a.plan
  obtain ⟨blocks,flat,al'⟩ := segments plan.pass al
  refine ⟨plan,t,h,ys,m,gone,hist,blocks,go,aud,sp,keys,nd,work,fw,bw,al,colors,flat,al',?_,?_⟩
  · intro sta edit l r
    obtain ⟨spine,w⟩ := weave plan.forward plan.reverse l r
    exact ⟨spine,w,fun _ h => h.unique w⟩
  have limit := packing_allowance xs
  rw [cost,show e.toSlab.sites = a.sites from rfl]
  omega

end DCH.Unified.Merger.TwoPhaseEngine
