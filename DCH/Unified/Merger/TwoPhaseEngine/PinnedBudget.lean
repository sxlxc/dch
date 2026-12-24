module
public import DCH.Unified.Merger.TwoPhaseEngine.SourcePinned
public import DCH.Unified.Merger.TwoPhaseEngine.OrderedPatch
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

theorem installed {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
    {blocks : List (HeldSegment S H tab)} {ys : List SiteData}
    (models : blocks.Forall₂ (CandidateModels (!b) τ) ys) :
    ∀ y ∈ ys, y.polarity = b ∧ y.closed = true ∧
      SplitterFast.fastSplitter.closed y.handle y.entries (SplitterIO.allBoth _)
        y.splitterPhi y.storage := by
  induction models with
  | nil => simp
  | cons model _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|tail
    · obtain ⟨closed,pol,tree⟩ := model.2.2.2
      exact ⟨by simpa using pol,closed,tree⟩
    exact ih _ tail

/-- A single archive plan pays for the physical coalescing traversal,
including every temporary source tree and the closed candidate output. -/
theorem pinnedBudget_runs (e : Stage2Input τ scan) (plan : e.toSlab.window.Plan 125)
    {start : State} {base : Heap} {rel : _ → SiteData → Prop} {zs : List SiteData}
    (stack : CoalescingStack (fun j band => Pinned.Ready j base scan.data (!b) τ band)
      base rel start.heap (saved start (arg 3)) plan.raw.reverse zs plan.core.blocks.reverse)
    (inc : Seed.Contains e.frame base)
    (zero : saved start (arg 9) = .nil) (empty : saved start (cell 31) = .nil)
    (legal : J.Legal) (regs : Fin R_win → Word) (nil : regs (win 8) = .nil) :
    let cap := start.size + 10*(1+xs.length+plan.core.blocks.length)
    let input := Banks.store regs start.reg start.heap
    ∃ t g ys k, (sourceWindows b).Runs input t k cap ∧ WideAudit (sourceWindows b) input t k cap ∧
      Pushed (!b) g .nil t.heap ys ∧ Worklist t.heap ys.reverse ∧
      plan.core.blocks.Forall₂ (CandidateModels (!b) τ) ys ∧
      (∀ y ∈ ys, y.polarity = b ∧ y.closed = true ∧
        SplitterFast.fastSplitter.closed y.handle y.entries (SplitterIO.allBoth _)
          y.splitterPhi y.storage) ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      (∀ i, i ∈ t.heap ↔ i ∈ base ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
      plan.traversal + plan.publication + (k + archiveReserve ys) +
        388*(1+extraRate)*plan.bank ≤ 388*(1+extraRate)*e.toSlab.window.oldPotential 125 +
          (4500004*(1+extraRate))*(1+xs.length) := by
  intro cap input
  obtain ⟨src,⟨j,path⟩,_⟩ := e.lanes b
  have full : Tagged base (scan.data.lane b) j := by
    apply path.move
    intro w mw
    obtain ⟨_,_,eq⟩ := List.append_of_mem mw
    obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read path eq
    exact lookup_same inc (Finmap.mem_of_lookup_eq_some rd)
  obtain ⟨t,g,ys,k,run,_,_,out,work,models,clean,keys,cost⟩ :=
    sourcePinned_runs e.toSlab plan stack zero empty legal full src regs nil
  obtain ⟨space,bill⟩ := source_charge e.toSlab plan
  have go : (sourceWindows b).Runs input t k cap := run.mono le_rfl
    (by rw [Nat.add_assoc];exact Nat.add_le_add_left space _)
  exact ⟨t,g,ys,k,go,wide_audit go,out,work,models,installed models,clean,keys,
    (Nat.add_le_add_right (Nat.add_le_add_left cost _) _).trans bill⟩

end Second

end DCH.Unified.Merger.TwoPhaseEngine
