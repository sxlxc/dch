module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRange
import Mathlib.Tactic

/-! The two extra reverse sweeps each require only a constant multiple of the same allowance. -/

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

variable {x finalX : Data} {base : Heap} {o : Forward.Memory} {ys : List SiteData} {time : ℕ}
  {j₀ : Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {other : CandidateTable (edited job τ)}

def openingRate := 239 * refineRate

theorem OpenRange.bill (zone : OpenRange job τ l' r' c' e')
    (geo : Cross.Model τ (painted τ I K) I job.x priorCols)
    (step : PaintedStep first) (out : Solved x b τ j₀ (182 + damage job τ) o ys time other base)
    (left : l' ≤ j₀.a.point.1) (right : j₀.d.point.1 ≤ r')
    (saved : Second.marked τ ys ⊆ marks τ finalX) :
    TreeBill (archiveReserve [j₀.z]) (archiveReserve ys) time
      (openingRate * Traversal.available first finalX) := by
  obtain ⟨i,j,_,lo,hi,len,foot⟩ := zone.covered
  have cost := foot.charge len geo step out rfl rfl (lo.trans left) (right.trans hi) saved
  apply le_trans cost
  apply Nat.add_le_add_left
  rw [openingRate,Nat.mul_comm 239,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold Traversal.available Traversal.allowance DisjointCoreBack.units
  omega

theorem OpenRange.restrict {l r : ℝ} (zone : OpenRange job τ l' r' c' e')
    (lo : l' ≤ l) (hi : r ≤ r') : OpenRange job τ l r c' e' := by
  obtain ⟨i,j,n,a,b,h,f⟩ := zone.covered
  exact ⟨⟨(count_sub _ lo le_rfl).trans zone.zone.left,
      (count_sub _ le_rfl hi).trans zone.zone.right,zone.zone.center⟩,
    ⟨i,j,n,a.trans lo,hi.trans b,h,f⟩⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
