module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSlots
import Mathlib.Tactic

/-! Two simultaneous open ends with no interior contact form a single reverse replacement. -/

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
local notation "Ar" => HeldSegment S R before
local notation "Br" => HeldSegment S R other
variable {m n : HeldSegment S R before} {hit : Point}
  {front back : List (HeldSegment S R other)}

variable {l₀ h₀ : Point} {zs : List SiteData}

theorem join_pieces (wing : ∀ b, ReverseWing view V T left right b)
    (keyL : m.b.point = l₀) (edgeL : m.b.l = left)
    (keyR : n.a.point = h₀) (edgeR : n.a.r = right)
    (west : List.Forall₂ (History.Corresponds τ) (stored m.cells) ys)
    (east : List.Forall₂ (History.Corresponds τ) (stored n.cells) zs)
    (run : DoubleRead view read m n front cost) :
    ∃ (a : LowSlot τ S R before other l₀ ys) (b : HighSlot τ S R before other h₀ zs),
      ∃ cells, front = [a.bridge b cells] := by
  cases run with
  | @join a b c f i j u z start stop one two head tail lo hi fst snd _ _ keepL keepR
      _ _ _ _ _ _ _ _ _ front core back repairL repairR inside =>
    have low : i.origin.1 ≤ left.1 := by
      rw [←edgeL]
      by_contra! lt
      exact ((show i.origin.1 < b.point.1 from lo.valid.2.1.1).trans b.column.2).not_ge
        (b.edge.2.2.2 _ i.rays.vertex lt)
    have high : right.1 ≤ j.origin.1 := by
      rw [←edgeR]
      exact c.edge.2.2.2 _ j.rays.vertex
        (c.column.1.trans (show c.point.1 < j.origin.1 from hi.valid.2.1.1))
    obtain ⟨p,l,rfl⟩ := west_plan (wing false) west fst low repairL keepL
    obtain ⟨q,r,rfl⟩ := east_plan (wing true) east snd high repairR keepR
    refine ⟨⟨b,keyL,i,start,p⟩,⟨c,keyR,j,stop,q⟩,l.append (core.append r),?_⟩
    simp only [LowSlot.bridge,append_cells]

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
