module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedShell
import Mathlib.Tactic

/-! Both boundary blocks can be replaced without disturbing the remaining projections. -/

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

theorem split_shell
    (edge : Shell τ view w.faces.p.point w.faces.q.point w.pair.back.blocks whole core vs)
    (pos : edge.position w.faces.part.before.spans w.faces.part.after.spans)
    (wing : Margins w hist edge) :
    vs = (edge.prefix_ ++ wing.pre) ++ (PhysMergerStep.stream true hist ++
      (wing.post ++ edge.suffix_)) ∧
    ∃ (l : Opposite (K:=R) (storedRows (UpperChain V) rfl) w.faces.part.before.bands)
      (r : Opposite (K:=R) (storedRows (UpperChain V) rfl) w.faces.part.after.bands),
      List.Forall₂ (History.Corresponds τ) (outside l) (edge.prefix_ ++ wing.pre) ∧
      List.Forall₂ (History.Corresponds τ) (outside r) (wing.post ++ edge.suffix_) := by
  obtain ⟨u,v,z,cut⟩ := old_blocks w.faces.part w.pair.back
  have shape : w.pair.back.blocks = (edge.west ++ wing.west) ++
      (wing.live ++ (wing.east ++ edge.east)) := by
    simp only [edge.old_eq,wing.shape,List.append_assoc]
  have lsize : (edge.west ++ wing.west).length = u.blocks.length := by
    rw [List.length_append,wing.first,←pos.1]
    exact w.faces.part.before.spans_blocks u
  have rsize : (wing.east ++ edge.east).length = z.blocks.length := by
    rw [List.length_append,wing.last,←pos.2]
    exact w.faces.part.after.spans_blocks z
  obtain ⟨l,_,r⟩ := strip_lengths (shape.symm.trans cut) lsize rsize
  refine ⟨edge.source.trans (by simp only [wing.eq,List.append_assoc]),u,z,?_,?_⟩
  · rw [←Border.outside_blocks,←l]
    exact traced_append edge.beforeLow wing.low
  rw [←Border.outside_blocks,←r]
  exact traced_append wing.high edge.beforeHigh

open GuardIndex

/-- The old reverse blocks touching the slab are precisely the suffix and prefix indicated
by the two old projections. The outer rows and all forward wings remain in order. -/
structure Plan (d : Passage first s y events div initial final work) (us vs : List SiteData)
    {read : GuardAccess}
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read) where
  edge : Outer d m
  position : edge.position first.pass.ctx.w.faces.part.before.spans first.pass.ctx.w.faces.part.after.spans
  wing : Margins first.pass.ctx.w first.pass.ctx.rows edge
  left : Outlook.side us b = edge.prefix_ ++ wing.pre
  right : Outlook.side vs b = wing.post ++ edge.suffix_
  install : ∀ {blocks : List (Reverse.Block job τ (Reverse.table job τ))} {ys : List SiteData},
    Recast τ m.middle blocks ys →
    Nonempty (History.Pair τ (oldInner job τ) (edited job τ) (job.x.family τ b)
      (job.x.family τ (!b))
      (Outlook.side us (!b) ++ d.result.sta ++ Outlook.side vs (!b))
      (edge.prefix_ ++ ys ++ edge.suffix_))

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
