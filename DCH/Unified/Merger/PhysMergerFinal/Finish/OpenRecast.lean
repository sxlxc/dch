module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSlots
import Mathlib.Tactic

/-! Replacement cells may have arbitrary internal splits as long as their outer endpoints are unchanged. -/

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
  (a₁ : LowSlot τ S R before other l₀ ys)
  (a₂ : HighSlot τ S R before other h₀ zs)
  {tip : EdgeEquality T S R} {hs : List SiteData}

private theorem one {m n : Br} (eq : limits m = limits n)
    (copy : List.Forall₂ (History.Corresponds τ) (stored n.cells) hs) :
    Recast τ [m] [n] hs := by
  refine ⟨congrArg (fun x => [x]) eq.symm,?_⟩
  simpa only [TracedRows,Seeding.records,List.flatMap_cons,List.flatMap_nil,List.append_nil] using copy

theorem LowSlot.install (model : HeldSites other a₁.data.start (.equality tip))
    (cells : HeldSites other a₁.data.start (.equality tip))
    (copy : List.Forall₂ (History.Corresponds τ) (stored cells) hs) :
    Recast τ [a₁.piece tip model] [a₁.piece tip cells] (a₁.data.kept ++ hs) := by
  refine one ?_ ?_
  · rfl
  change List.Forall₂ _ (stored (a₁.data.ext.append cells)) _
  rw [stored_append]
  exact joined_lists a₁.data.stable copy

theorem HighSlot.install (model : HeldSites other (.equality tip) a₂.data.stop)
    (cells : HeldSites other (.equality tip) a₂.data.stop)
    (copy : List.Forall₂ (History.Corresponds τ) (stored cells) hs) :
    Recast τ [a₂.piece tip model] [a₂.piece tip cells] (hs ++ a₂.data.kept) := by
  refine one ?_ ?_
  · rfl
  change List.Forall₂ _ (stored (cells.append a₂.data.ext)) _
  rw [stored_append]
  exact joined_lists copy a₂.data.stable

theorem LowSlot.installBoth (model : HeldSites other a₁.data.start a₂.data.stop)
    (cells : HeldSites other a₁.data.start a₂.data.stop)
    (copy : List.Forall₂ (History.Corresponds τ) (stored cells) hs) :
    Recast τ [a₁.bridge a₂ model] [a₁.bridge a₂ cells] (a₁.data.kept ++ hs ++ a₂.data.kept) := by
  refine one ?_ ?_
  · rfl
  change List.Forall₂ _ (stored (a₁.data.ext.append (cells.append a₂.data.ext))) _
  rw [stored_append,stored_append,List.append_assoc]
  exact joined_lists a₁.data.stable (joined_lists copy a₂.data.stable)

theorem concatenate {ps qs xs ys : List Br}
    (one : Recast τ ps xs hs) (two : Recast τ qs ys zs) :
    Recast τ (ps ++ qs) (xs ++ ys) (hs ++ zs) :=
  ⟨by rw [List.map_append,List.map_append,one.ends,two.ends],traced_append one.linked two.linked⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
