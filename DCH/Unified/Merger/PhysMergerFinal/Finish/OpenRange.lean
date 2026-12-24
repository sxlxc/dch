module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenColumns
import Mathlib.Tactic

/-! Opening ranges combine two charged old cells and a prefix or suffix of the reversed bands. -/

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

open GuardIndex Reestablish
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  (plan : Plan d us vs m)

open Launch (oldOuter)
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x
local notation "slabLeft" => first.pass.ctx.w.faces.p.point
local notation "slabRight" => first.pass.ctx.w.faces.q.point
local notation "chain" => UpperChain (discretize (oldInner job τ) (job.x.family τ (!b)))
local notation "count" => DCH.Merger.closedColumns
local notation "lowCell" => LowSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabLeft plan.wing.pre
local notation "highCell" => HighSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabRight plan.wing.post

variable (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
  (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))

local notation "endpoint" => Second.endpoints first.pass.ctx.toSlab (Reverse.bands first)
local notation "bands" => SiteBand.fuse (Reverse.bands first)

open MergerCharges
variable {l' r' c' e' : ℝ} {v : Point}

theorem short_end (S : Finset Point) (t : ℝ) :
    count (UpperChain S) t t ≤ 32 :=
  (closed_open_columns _ (upperChain_increasing S) _ _).trans (by simp [openColumns])

theorem center_left (eq : (endpoint false).getD slabRight = v) :
    v.1 ∈ Set.Icc slabLeft.1 slabRight.1 ∧
      count chain slabLeft.1 v.1 ≤ 182 + damage job τ := by
  have facts := first_tip (l₀:=slabLeft) (h₀:=slabRight)
    (SiteBand.fuse_correct (Reverse.history first).repaired.tiling
      (Reverse.history first).repaired.geometry.roofSite) (job.x.family τ (!b))
  change firstTip slabLeft slabRight bands = v at eq
  rw [←eq]
  exact ⟨facts.1,(closed_open_columns _ (upperChain_increasing _) _ _).trans
    ((Nat.add_le_add_right (facts.2.trans (all_fringes first)) _).trans (by omega))⟩

theorem center_right (eq : (endpoint true).getD slabLeft = v) :
    v.1 ∈ Set.Icc slabLeft.1 slabRight.1 ∧
      count chain v.1 slabRight.1 ≤ 182 + damage job τ := by
  have facts := last_tip (l₀:=slabLeft) (h₀:=slabRight)
    (SiteBand.fuse_correct (Reverse.history first).repaired.tiling
      (Reverse.history first).repaired.geometry.roofSite) (job.x.family τ (!b))
  change lastTip slabLeft slabRight bands = v at eq
  rw [←eq]
  exact ⟨facts.1,(closed_open_columns _ (upperChain_increasing _) _ _).trans
    ((Nat.add_le_add_right (facts.2.trans (all_fringes first)) _).trans (by omega))⟩

structure OpenRange (job : Start.Work root I J K G u b flip p xs h f src out)
    (τ : Params) (l r c e : ℝ) : Prop where
  zone : OpeningSpan (oldInner job τ) (job.x.family τ (!b)) l r c e (182 + damage job τ)
  covered : ∃ i j n, i ≤ l ∧ r ≤ j ∧ n ≤ 28 ∧ Foot
    (Axis.columns τ (painted τ I K) job.x) job.x n i j

include model fixed

theorem Plan.left_range (low : lowCell) (eq : endpoint false = some v) :
    OpenRange job τ low.data.start.point.1 v.1 slabLeft.1 v.1 := by
  have left := plan.left_anchor model fixed low
  have mid := center_left (first:=first) (v:=v) (by rw [eq];rfl)
  exact ⟨⟨left.2,short_end _ _,mid.2⟩,
    ⟨_,_,_,le_rfl,mid.1.2,by decide,left.1.append (center_foot (first:=first) model fixed)⟩⟩

theorem Plan.right_range (high : highCell) (eq : endpoint true = some v) :
    OpenRange job τ v.1 high.data.stop.point.1 v.1 slabRight.1 := by
  have right := plan.right_anchor model fixed high
  have mid := center_right (first:=first) (v:=v) (by rw [eq];rfl)
  exact ⟨⟨short_end _ _,right.2,mid.2⟩,
    ⟨_,_,_,mid.1.1,le_rfl,by decide,(center_foot (first:=first) model fixed).append right.1⟩⟩

theorem Plan.joined_range (low : lowCell) (high : highCell) (eq : endpoint false = none) :
    OpenRange job τ low.data.start.point.1 high.data.stop.point.1 slabLeft.1 slabRight.1 := by
  have left := plan.left_anchor model fixed low
  have right := plan.right_anchor model fixed high
  have mid := center_left (first:=first) (v:=slabRight) (by rw [eq];rfl)
  exact ⟨⟨left.2,right.2,mid.2⟩,⟨_,_,_,le_rfl,le_rfl,le_rfl,
    (left.1.append (center_foot (first:=first) model fixed)).append right.1⟩⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
