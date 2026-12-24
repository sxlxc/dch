module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenWings
import Mathlib.Tactic

/-! Identify the two old physical rows for every open boundary and transfer all farther rows by their unchanged tokens. -/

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

open GuardIndex
variable {cursor : Cursor (UpperChain (discretize S R)) i₀.origin.1}
  {low : NewEnd} {high : NewEnd}
  {a : OldEnd} {b : OldEnd}

theorem west_plan {cells : HeldSites before (.equality a₀) (.equality b₀)}
    {tip : HeldSites before (.equality a₀) (.selected i₀)}
    {old : Archived before (.selected i₀) (.equality b₀)}
    {side : HeldSites other (.equality c₁) (.selected u₀)}
    (wing : ReverseWing view V T left right false)
    (prior : List.Forall₂ (History.Corresponds τ) (stored cells) ys)
    (piece : cells.LastOpen tip old) (lt : i₀.origin.1 ≤ left.1)
    (fresh : WingRead view cursor false tip side cost) (eq : c₁.point = a₀.point) :
    ∃ p : West τ before other b₀ i₀ c₁ ys,
      ∃ inside : HeldSites other p.start (.selected u₀), side = p.ext.append inside := by
  obtain ⟨arc,rfl,_⟩ := piece
  cases fresh with
  | left head anchor front result same action =>
    rw [stored_append,stored_append,List.append_assoc] at prior
    obtain ⟨kept,zs,stay,two,rfl⟩ := Border.split_rows prior
    cases two with
    | cons one rest =>
      cases rest with
      | cons two empty =>
        cases empty
        have l := anchor.order.1.trans_le lt
        exact ⟨⟨_,anchor,arc,_,(token_ends head front same).1 eq,front,kept,_,_,rfl,one,two,
          wing_cells wing head front same (head.order.trans_lt l) l stay⟩,result,rfl⟩

theorem east_plan {cells : HeldSites before (.equality a₀) (.equality b₀)}
    {tip : HeldSites before (.selected i₀) (.equality b₀)}
    {old : Archived before (.equality a₀) (.selected i₀)}
    {side : HeldSites other (.selected u₀) (.equality c₂)}
    (wing : ReverseWing view V T left right true)
    (prior : List.Forall₂ (History.Corresponds τ) (stored cells) ys)
    (piece : cells.FirstOpen tip old) (lt : right.1 ≤ i₀.origin.1)
    (fresh : WingRead view cursor true tip side cost) (eq : c₂.point = b₀.point) :
    ∃ p : East τ before other a₀ i₀ c₂ ys,
      ∃ inside : HeldSites other (.selected u₀) p.stop, side = inside.append p.ext := by
  obtain ⟨arc,rfl,_⟩ := piece
  cases fresh with
  | right anchor tail result back same action =>
    cases prior with
    | cons one rest =>
      cases rest with
      | cons two stay =>
        have l := lt.trans_lt anchor.order.1
        exact ⟨⟨_,anchor,arc,_,(token_ends tail back same).2 eq,back,_,_,_,rfl,one,two,
          wing_cells wing tail back same l (l.trans_le tail.order) stay⟩,result,rfl⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
