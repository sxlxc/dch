module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAligned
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


variable {c' : SpineCore.Columns} {leftRows rightRows ys zs leading trailing old middle : List SiteData}
  {g : SiteData → SiteData}

theorem intervals (piece : Choices τ S R before other a₀ b₀ ll rr low high ys zs core whole)
    (al : AlignedPieces leading trailing piece)
    (idleL : ll = false → leftRows = [] ∧ low = some a₀)
    (idleR : rr = false → rightRows = [] ∧ high = some b₀)
    (prev : SpineCore.Interval c a₀.1 b₀.1 old)
    (anchorL : ∀ a : LowSlot τ S R before other a₀ ys, ll = true →
      SpineCore.Interval c a.data.start.point.1 a₀.1 leftRows)
    (anchorR : ∀ a : HighSlot τ S R before other b₀ zs, rr = true →
      SpineCore.Interval c b₀.1 a.data.stop.point.1 rightRows)
    (inside : ∀ a b : Point, low = some a → high = some b → SpineCore.Interval c' a.1 b.1 middle)
    (empty_ : low = none → middle = [])
    (placed : ∀ (i j : SiteEnd T S R) (xs : List SiteData), xs ⊆ leading ++ trailing →
      Replacement τ i j other xs → SpineCore.Interval c' i.point.1 j.point.1 (xs.map g)) :
    ∃ a b, SpineCore.Interval c a b (leftRows ++ old ++ rightRows) ∧
      SpineCore.Interval c' a b (leading.map g ++ middle ++ trailing.map g) := by
  cases piece with
  | closed =>
    obtain ⟨rfl,lo⟩ := idleL rfl
    obtain ⟨rfl,hi⟩ := idleR rfl
    obtain ⟨rfl,rfl⟩ := al
    exact ⟨_,_,by simpa using prev,by simpa using inside _ _ lo hi⟩
  | left a e =>
    obtain ⟨rfl,hi⟩ := idleR rfl
    obtain ⟨l,rfl⟩ := al
    have p := placed _ _ _ (by simp) l
    refine ⟨a.data.start.point.1,b₀.1,?_,?_⟩
    · simpa only [List.append_nil] using glue (anchorL a rfl) prev
    · simpa only [List.map_nil,List.append_nil] using glue p (inside _ _ rfl hi)
  | right a e =>
    obtain ⟨rfl,lo⟩ := idleL rfl
    obtain ⟨rfl,r⟩ := al
    exact ⟨_,_,glue prev (anchorR a rfl),glue (inside _ _ lo rfl) (placed _ _ _ (by simp) r)⟩
  | both a b e f =>
    obtain ⟨l,r⟩ := al
    have one := placed _ _ _ (List.subset_append_left ..) l
    have two := placed _ _ _ (List.subset_append_right ..) r
    exact ⟨_,_,glue (glue (anchorL a rfl) prev) (anchorR b rfl),
      glue (glue one (inside _ _ rfl rfl)) two⟩
  | joined a b =>
    refine ⟨_,_,glue (glue (anchorL a rfl) prev) (anchorR b rfl),?_⟩
    rw [empty_ rfl,List.append_nil,← List.map_append]
    exact placed _ _ _ (List.Subset.refl _) al

end Fuse
end DCH.Unified.Merger.PhysMergerFinal.Finish
