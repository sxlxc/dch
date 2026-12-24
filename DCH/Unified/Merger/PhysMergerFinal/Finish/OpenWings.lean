module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPlan
public import DCH.Unified.Merger.PhysMergerFinal.Border.MarkedBlocks
import Mathlib.Tactic

/-! On each open side the shield is incident to two archived cells. The rest of that block survives. -/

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

open Historical.ReverseWing
variable {a₀ b₀ : EdgeEquality V S R} {i₀ : PointCertificate V S R}
  {c₁ c₂ : EdgeEquality T S R} {u₀ : PointCertificate T S R}
  {ys : List SiteData}
local notation "OldEnd" => SiteEnd V S R
local notation "NewEnd" => SiteEnd T S R
local notation "OldEq" => EdgeEquality V S R
local notation "NewEq" => EdgeEquality T S R
local notation "OldPt" => PointCertificate V S R
local notation "NewPt" => PointCertificate T S R

/-- The last two old rows, followed by the fixed geometry for their replacement.
The physical splitters at the new endpoints may be chosen separately. -/
structure West (τ : Params) (src : CandidateTable V) (rows : CandidateTable T)
    (a : OldEq) (i : OldPt) (n : NewEq) (ys : List SiteData) where
  prior : OldEnd
  anchor : HeldCell src prior (.selected i)
  arc : Archived src (.selected i) (.equality a)
  start : NewEnd
  fixed : start.point = prior.point
  ext : HeldSites rows (.equality n) start
  kept : List SiteData
  first : SiteData
  second : SiteData
  source : ys = kept ++ [first,second]
  one : History.Corresponds τ (⟨prior,.selected i,anchor⟩ : Exchange.Record src S R) first
  two : History.Corresponds τ (⟨.selected i,.equality a,.payload arc⟩ : Exchange.Record src S R) second
  stable : List.Forall₂ (History.Corresponds τ) (stored ext) kept

/-- The first two old rows, with the remaining suffix in its original order. -/
structure East (τ : Params) (src : CandidateTable V) (rows : CandidateTable T)
    (a : OldEq) (i : OldPt) (n : NewEq) (ys : List SiteData) where
  prior : OldEnd
  anchor : HeldCell src (.selected i) prior
  arc : Archived src (.equality a) (.selected i)
  stop : NewEnd
  fixed : stop.point = prior.point
  ext : HeldSites rows stop (.equality n)
  kept : List SiteData
  first : SiteData
  second : SiteData
  source : ys = first :: second :: kept
  one : History.Corresponds τ (⟨.equality a,.selected i,.payload arc⟩ : Exchange.Record src S R) first
  two : History.Corresponds τ (⟨.selected i,prior,anchor⟩ : Exchange.Record src S R) second
  stable : List.Forall₂ (History.Corresponds τ) (stored ext) kept

theorem token_ends {l r : OldEnd} {i j : NewEnd} (a : HeldSites before l r)
    (b : HeldSites other i j) (eq : tokens b = tokens a) :
    (i.point = l.point → j.point = r.point) ∧ (j.point = r.point → i.point = l.point) := by
  induction a generalizing i j with
  | done =>
    cases b with
    | done => exact ⟨id,id⟩
    | step => contradiction
  | @step l m r c s ih =>
    cases b with
    | done => contradiction
    | @step i n j e t =>
      obtain ⟨pair,rest⟩ := List.cons.inj eq
      exact ⟨fun _ => (ih t rest).1 (Prod.mk.inj (Prod.mk.inj pair).2).1,
        fun _ => (Prod.mk.inj pair).1⟩

theorem shield_left (hit : Boundary.west w = true) (key : b₀.point = w.faces.p.point)
    (old : Archived before (.selected i₀) (.equality b₀)) : i₀.origin.1 ≤ left.1 := by
  have eq := (Boundary.on_left b₀ key hit).1
  rw [←eq]
  by_contra! lt
  exact ((show i₀.origin.1 < b₀.point.1 from old.valid.2.1.1).trans b₀.column.2).not_ge
    (b₀.edge.2.2.2 _ i₀.rays.vertex lt)

theorem shield_right (hit : Boundary.east w = true) (key : a₀.point = w.faces.q.point)
    (old : Archived before (.equality a₀) (.selected i₀)) : right.1 ≤ i₀.origin.1 := by
  have eq := (Boundary.on_right a₀ key hit).2
  rw [←eq]
  exact a₀.edge.2.2.2 _ i₀.rays.vertex
    (a₀.column.1.trans (show a₀.point.1 < i₀.origin.1 from old.valid.2.1.1))

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
