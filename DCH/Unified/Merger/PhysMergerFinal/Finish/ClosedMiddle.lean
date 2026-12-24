module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardArchive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceBefore
public import DCH.Unified.Merger.PhysMergerFinal.Border.WindowPair
public import DCH.Unified.Merger.PhysMergerFinal.Border.Margins
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineRebuild
public import DCH.Unified.Merger.PhysMergerFinal.Border.ProtectedEnds
import Mathlib.Tactic

/-! A slab with both anchor columns enclosed has no partial reverse bands. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

private theorem left_absent (m : BandMargins S T H) (w : Historical.Margin l r)
    (eq : l = r) (a : m.Left w) : m.left = none := by
  cases w with
  | same => exact a
  | inverted _ _ lt =>
    exact (lt.ne (congrArg (fun y => y.point.1) eq)).elim

private theorem right_absent (m : BandMargins S T H) (w : Historical.Margin l r)
    (eq : l = r) (a : m.Right w) : m.right = none := by
  cases w with
  | same => exact a
  | inverted _ _ lt =>
    exact (lt.ne (congrArg (fun y => y.point.1) eq)).elim

private theorem no_fringe (cells : Historical.Sites tab i j) :
    cells.bands.filter (fun b => !b.fringe) = cells.bands := by
  induction cells with
  | done => rfl
  | step cell _ ih =>
    cases cell <;> simp only [Historical.Sites.bands,List.filter_cons,ih] <;> rfl

def Closed (first : First a target elapsed τ) :=
  first.pass.ctx.w.faces.p.point.1 ≤ (job.lo.eval τ).1 ∧
    (job.hi.eval τ).1 ≤ first.pass.ctx.w.faces.q.point.1

theorem middle (d : Passage first s y events div initial final work)
    (bound : Closed first) {credit : ℕ}
    (win : Second.Flanks first.pass.ctx.toSlab (Reverse.bands first) d.result.op credit) :
    win.patch.window.live.bands = SiteBand.fuse (Reverse.bands first) ∧
    win.patch.window.live.bands = ArchiveWindow.interiorBands (Reverse.bands first) ∧
    win.patch.low.point.1 = first.pass.ctx.w.faces.p.point.1 ∧
    win.patch.high.point.1 = first.pass.ctx.w.faces.q.point.1 := by
  have l := win.reached.1.resolve_right bound.1.not_gt
  have r := win.reached.2.resolve_right bound.2.not_gt
  obtain ⟨m,eq,lo,hi⟩ := win.closed
  have a := left_absent m _ l lo
  have b := right_absent m _ r.symm hi
  have same : win.patch.window.live.bands = SiteBand.fuse (Reverse.bands first) := by
    simp only [BandMargins.close,BandMargins.front,BandMargins.back,a,b,
      List.append_nil] at eq
    exact eq
  refine ⟨same,?_,win.patch.lowColumn.trans (congrArg (fun y => y.point.1) l),
    win.patch.highColumn.trans (congrArg (fun y => y.point.1) r)⟩
  unfold ArchiveWindow.interiorBands
  rw [←same]
  exact (no_fringe win.patch.window.live).symm

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
