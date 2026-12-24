module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedFlanks
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TracedPorts
import Mathlib.Tactic

/-! In a closed slab the reverse pass neither opens nor extends an adjacent block. -/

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

open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {view : SpliceView} {left right : Point} {read : GuardAccess}
  {other : CandidateTable T} {before : CandidateTable V}
  {head : List (HeldSegment S R before)} {core whole : List (HeldSegment S R other)}
  {low high : Option Point} {cost : ℕ}
  {hist : List (Bool × SiteData)} {own : SpliceView.AnchorOwners view}
  {w : History.Guarded τ S V T H R us vs view left right own}

theorem action_same (run : BoundaryAction view read left right head low high core whole cost)
    (lo : inward view false left = false) (hi : inward view true right = false) :
    whole = core := by
  cases run <;> simp_all

theorem shell_shape
    (edge : Shell τ view w.faces.p.point w.faces.q.point w.pair.back.blocks whole core vs)
    (pos : edge.position w.faces.part.before.spans w.faces.part.after.spans)
    (al : List.Forall₂ (HistoricalRow τ view R) w.faces.part.live.bands hist)
    (sub : PhysMergerStep.stream true hist ⊆ vs)
    (lo : inward view false w.faces.p.point = false)
    (hi : inward view true w.faces.q.point = false) :
    vs = edge.prefix_ ++ (PhysMergerStep.stream true hist ++ edge.suffix_) ∧
    ∃ (l : Opposite (K:=R) (storedRows (UpperChain V) rfl) w.faces.part.before.bands)
      (r : Opposite (K:=R) (storedRows (UpperChain V) rfl) w.faces.part.after.bands),
      List.Forall₂ (History.Corresponds τ) (outside l) edge.prefix_ ∧
      List.Forall₂ (History.Corresponds τ) (outside r) edge.suffix_ := by
  obtain ⟨m⟩ := margins edge pos al sub
  have same := m.eq
  rw [m.closed_left lo,m.closed_right hi,List.nil_append,List.append_nil] at same
  obtain ⟨u,v,z,cut⟩ := old_blocks w.faces.part w.pair.back
  obtain ⟨p,q⟩ := pos
  simp only [lo,hi,Bool.toNat_false,Nat.add_zero,Nat.zero_add] at p q
  obtain ⟨l,_,r⟩ := strip_lengths (edge.old_eq.symm.trans cut)
    (p.symm.trans (w.faces.part.before.spans_blocks u))
    (q.symm.trans (w.faces.part.after.spans_blocks z))
  refine ⟨edge.source.trans (by rw [same]),u,z,?_,?_⟩
  · rw [←Border.outside_blocks,←l]
    exact edge.beforeLow
  rw [←Border.outside_blocks,←r]
  exact edge.beforeHigh

theorem endpoints (bound : Closed first) :
    inward first.pass.ctx.view false first.pass.ctx.w.faces.p.point = false ∧
    inward first.pass.ctx.view true first.pass.ctx.w.faces.q.point = false := by
  have left : first.pass.ctx.view.leftEnd = some (job.lo.eval τ) := first.pass.ctx.fr.left
  have right : first.pass.ctx.view.rightEnd = some (job.hi.eval τ) := first.pass.ctx.fr.right
  simp [inward,left,right,bound.1,bound.2]

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
