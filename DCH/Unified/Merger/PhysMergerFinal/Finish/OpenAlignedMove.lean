module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAligned
import Mathlib.Tactic

/-! Transport the returned ordered bands between physically identical representations. -/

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
namespace Fuse
open EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}


open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {view : SpliceView} {left right : Point} {read : GuardAccess}
  {other : CandidateTable T} {before : CandidateTable V}
  {core whole : List (HeldSegment S R other)}
  {low high : Option Point}
  {own : SpliceView.AnchorOwners view}
  {w : History.Guarded τ S V T H R us vs view left right own}
  {ps qs ms : List SiteData} {a₀ b₀ : Point} {ll rr : Bool} {c : SpineCore.Columns}

variable {editedRows outRows : List SiteData}


private theorem next_same {x y z : SiteData} (u : GuardLift.Same x y)
    (v : GuardLift.Same y z) : GuardLift.Same x z := by
  refine ⟨u.inner.trans v.inner,u.keys.trans v.keys,u.lo.trans v.lo,u.hi.trans v.hi,
    u.handle.trans v.handle,u.tree,?_⟩
  have eq : x.entries = y.entries := by simp only [SiteData.entries,u.inner,u.keys]
  intro c ok
  have mid := u.permits c ok
  clear ok
  revert mid c
  rw [eq]
  exact v.permits

private theorem trans {xs ys zs : List SiteData} (l : List.Forall₂ GuardLift.Same xs ys)
    (r : List.Forall₂ GuardLift.Same ys zs) : List.Forall₂ GuardLift.Same xs zs := by
  induction l generalizing zs with
  | nil => cases r;exact .nil
  | cons u _ ih =>
    cases r with
    | cons v rest =>
      exact .cons (next_same u v) (ih rest)

theorem Replacement.transport {l r : SiteEnd T S R}
    (done : Replacement τ l r other ps) (a : List.Forall₂ GuardLift.Same ps qs) :
    Replacement τ l r other qs := by
  obtain ⟨_,out,same⟩ := done
  exact ⟨_,out,trans same a⟩

private theorem nilOf {xs ys : List SiteData} (a : List.Forall₂ GuardLift.Same xs ys)
    (e : xs = []) : ys = [] := by
  subst xs
  cases a
  rfl

theorem AlignedPieces.transport {L L' D D' : List SiteData}
    {piece : Choices τ S R before other a₀ b₀ ll rr low high ps qs core whole}
    (done : AlignedPieces L D piece)
    (l : List.Forall₂ GuardLift.Same L L') (r : List.Forall₂ GuardLift.Same D D') :
    AlignedPieces L' D' piece := by
  cases piece with
  | closed => exact ⟨nilOf l done.1,nilOf r done.2⟩
  | left => exact ⟨done.1.transport l,nilOf r done.2⟩
  | right => exact ⟨nilOf l done.1,done.2.transport r⟩
  | both => exact ⟨done.1.transport l,done.2.transport r⟩
  | joined =>
    exact Replacement.transport done (List.rel_append l r)

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
