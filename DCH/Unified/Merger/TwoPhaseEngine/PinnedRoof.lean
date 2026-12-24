module
public import DCH.Unified.Merger.TwoPhaseEngine.RoofBudget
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


open MergerBands ColumnRay Fusion CertRefine TaggedLane ArchiveWindow
namespace Second


private theorem combine {r d n a b i j k t l : ℕ}
    (h : k + r*a ≤ r*b + d*n) (q : t + l + i + 13192*a ≤ j + 13192*b + 153003240*n) :
    k + t + l + i + (r+13192)*a ≤ j + (r+13192)*b + (d+153003240)*n := by
  simp only [Nat.add_mul]
  omega

/-- The first clock is the actual hardware run including retirement
of all source trees. The second clock is the logical roof refinement
of precisely those candidates, with no change of archive plan. -/
theorem pinnedRoof_runs (e : Stage2Input τ scan) (plan : e.toSlab.window.Plan 125)
    {start : State} {base : Heap} {rel : _ → SiteData → Prop} {zs : List SiteData}
    (stack : CoalescingStack (fun j band => Pinned.Ready j base scan.data (!b) τ band)
      base rel start.heap (saved start (arg 3)) plan.raw.reverse zs plan.core.blocks.reverse)
    (inc : Seed.Contains e.frame base)
    (zero : saved start (arg 9) = .nil) (empty : saved start (cell 31) = .nil)
    (legal : J.Legal) (regs : Fin R_win → Word) (nil : regs (win 8) = .nil) :
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    let cap := start.size + 10*(1+xs.length+plan.core.blocks.length)
    let input := Banks.store regs start.reg start.heap
    ∃ t g ys k time, (sourceWindows b).Runs input t k cap ∧ WideAudit (sourceWindows b) input t k cap ∧
      Pushed (!b) g .nil t.heap ys ∧ Worklist t.heap ys.reverse ∧
      plan.core.blocks.Forall₂ (CandidateModels (!b) τ) ys ∧
      (∀ y ∈ ys, y.polarity = b ∧ y.closed = true ∧
        SplitterFast.fastSplitter.closed y.handle y.entries (SplitterIO.allBoth _)
          y.splitterPhi y.storage) ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      (∀ i, i ∈ t.heap ↔ i ∈ base ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
      RoofPass τ b S (scan.x.family τ (!b)) (storedRows (UpperChain T) rfl)
        e.toSlab.window.back plan.core.blocks ys plan.last plan.lookup time ∧
      plan.traversal + plan.publication + (k + archiveReserve ys) + time + plan.lookup +
        18*columnPotential S T + (388*(1+extraRate)+13192)*plan.bank ≤
          18*columnPotential S V + (388*(1+extraRate)+13192)*e.toSlab.window.oldPotential 125 +
          (4500004*(1+extraRate)+153003240)*(1+xs.length) := by
  intro S V T cap input
  obtain ⟨t,g,ys,k,run,audit,push,work,models,fresh,clean,keys,paid⟩ :=
    pinnedBudget_runs e plan stack inc zero empty legal regs nil
  obtain ⟨time,pass,bill⟩ := roof_budget e.toSlab plan models
  refine ⟨t,g,ys,k,time,run,audit,push,work,models,fresh,clean,keys,pass,?_⟩
  exact combine paid bill

end Second

end DCH.Unified.Merger.TwoPhaseEngine
