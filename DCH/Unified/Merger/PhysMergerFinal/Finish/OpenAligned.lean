module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseOpen
import Mathlib.Tactic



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

/-- The rows returned by each wing retain their positions in the final thread. -/
def AlignedPieces (leading trailing : List SiteData) :
    {ll rr : Bool} → {low high : Option Point} → {ys zs : List SiteData} →
    {core whole : List (HeldSegment S R other)} →
    Choices τ S R before other a₀ b₀ ll rr low high ys zs core whole → Prop
  | _, _, _, _, _, _, _, _, .closed .. => leading = [] ∧ trailing = []
  | _, _, _, _, _, _, _, _, .left a e .. =>
      Replacement τ a.data.start (.equality e) other leading ∧ trailing = []
  | _, _, _, _, _, _, _, _, .right a e .. =>
      leading = [] ∧ Replacement τ (.equality e) a.data.stop other trailing
  | _, _, _, _, _, _, _, _, .both a b e f .. =>
      Replacement τ a.data.start (.equality e) other leading ∧
        Replacement τ (.equality f) b.data.stop other trailing
  | _, _, _, _, _, _, _, _, .joined a b .. =>
      Replacement τ a.data.start b.data.stop other (leading ++ trailing)

theorem AlignedPieces.returned {p q : List SiteData}
    {piece : Choices τ S R before other a₀ b₀ ll rr low high ps qs core whole}
    (ready : AlignedPieces p q piece) (center : List SiteData)
    (none : low = Option.none → center = []) :
    ReturnedPieces center (p ++ center ++ q) piece := by
  cases piece with
  | closed =>
    obtain ⟨rfl,rfl⟩ := ready
    exact List.append_nil _
  | left =>
    obtain ⟨a,rfl⟩ := ready
    exact ⟨_,a,List.append_nil _⟩
  | right =>
    obtain ⟨rfl,b⟩ := ready
    exact ⟨_,b,rfl⟩
  | both =>
    exact ⟨_,_,ready.1,ready.2,List.append_assoc ..⟩
  | joined =>
    rw [none rfl,List.append_nil]
    exact ready

variable {r₀ : Block.Frame (3+N)} (q : Block.Routed r₀ y events div initial final s a elapsed work)
open Block

def AlignedFill (us vs : List SiteData) (ll rr : Bool) (leading trailing : List SiteData) :=
  ∀ᶠ t in levels, ∀ (first : First a (Finish.middle r₀) elapsed t)
    (d : Passage first s y events div initial final work),
    Split d.result.heap (CrossingWire.eventHeap (emitted events)) q.selected.archive →
    ∀ (read : GuardAccess)
      (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read)
      (plan : Plan d us vs m) (piece : plan.Batch),
      ll = Boundary.west first.pass.ctx.w ∧ rr = Boundary.east first.pass.ctx.w ∧
        AlignedPieces leading trailing piece

end Fuse
end DCH.Unified.Merger.PhysMergerFinal.Finish
