module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReceipt
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorOutcome
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBudget
import Mathlib.Tactic

/-! The same opening payment controls processing time and the number of produced cells. -/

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
open MergerCharges

namespace EnclosedSpan.SweepEdges
variable {g : Heap} {x w : SiteData} {ys : List SiteData} {time : ℕ}
  {p₁ p₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {finalX : Data} {c' e' : ℝ}
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x

namespace MachineArc

theorem Receipt.budget {inv : Signals} {legalLeft legalRight : Bool} {u₁ u₂ : Loc}
    {start finish : Word} {after : Store Device 10}
    (doc : Receipt job τ legalLeft legalRight inv g x w p₁ p₂ u₁ u₂ start finish after ys time)
    (geo : Cross.Model τ (painted τ I K) I job.x priorCols)
    (step : PaintedStep first) :
    OpenBudget first finalX (siteReserve x + siteReserve w) ys
      (overhead legalLeft legalRight + time) (rate + overhead legalLeft legalRight) 57 := by
  apply OpenBudget.overhead
  intro marked
  refine ⟨doc.paid geo step marked,?_⟩
  obtain ⟨_,_,_,_,_,done⟩ := doc.result
  obtain ⟨_,_,_,_,_,_,range⟩ := doc.guards.range
  obtain ⟨_,_,_,j,m,n,ok,lo,hi,_⟩ := done.frame
  exact range.size_bound geo step ok (by rw [lo]) (by rw [hi]) marked

end MachineArc

namespace Anchor
theorem Outcome.budget {t : Forward.Memory}
    (paid : Outcome job τ g x p₁ p₂ t ys time)
    (range : OpenRange job τ p₁.point.1 p₂.point.1 c' e')
    (geo : Cross.Model τ (painted τ I K) I job.x priorCols)
    (step : PaintedStep first) :
    OpenBudget first finalX (siteReserve x) ys time rate 57 := by
  intro marked
  refine ⟨paid.charge range geo step marked,?_⟩
  obtain ⟨_,_,_,j,n,done,lo,hi,_⟩ := paid.frame
  exact range.size_bound geo step done (by rw [lo]) (by rw [hi]) marked

end Anchor
end EnclosedSpan.SweepEdges
end DCH.Unified.Merger.PhysMergerFinal.Finish
