module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSplice
import Mathlib.Tactic

/-! Remove exactly two rows from each open end, preserve the old order elsewhere, and certify the replacement. -/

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

abbrev Plan.Batch := Choices τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain ((painted τ I K).side b).toFinset) rfl)
  (Reverse.table job τ) first.pass.ctx.w.faces.p.point first.pass.ctx.w.faces.q.point
  (Boundary.west first.pass.ctx.w) (Boundary.east first.pass.ctx.w)
  (Second.endpoints first.pass.ctx.toSlab (Reverse.bands first) false)
  (Second.endpoints first.pass.ctx.toSlab (Reverse.bands first) true)
  plan.wing.pre plan.wing.post d.result.op.blocks m.middle

def previous (active : Bool) (xs : List SiteData) := xs.take (xs.length - 2 * active.toNat)

def following (active : Bool) (xs : List SiteData) := xs.drop (2 * active.toNat)

theorem Plan.replay (piece : plan.Batch) {ys : List SiteData}
    (replacement : piece.Accepts d.result.edit ys) :
    let l := Boundary.west first.pass.ctx.w
    let r := Boundary.east first.pass.ctx.w
    2 * l.toNat ≤ (Outlook.side us b).length ∧
    2 * r.toNat ≤ (Outlook.side vs b).length ∧
    Nonempty (History.Pair τ (oldInner job τ) (edited job τ) (job.x.family τ b)
      (job.x.family τ (!b))
      (Outlook.side us (!b) ++ d.result.sta ++ Outlook.side vs (!b))
      (previous l (Outlook.side us b) ++ ys ++ following r (Outlook.side vs b))) := by
  obtain ⟨parts⟩ := piece.splice (recast_core d.result.weave) replacement
  intro l r
  have one : Outlook.side us b = (plan.edge.prefix_ ++ parts.before) ++ parts.low := by
    exact plan.left.trans ((congrArg (plan.edge.prefix_ ++ ·) parts.sourceL).trans
      (List.append_assoc ..).symm)
  have two : Outlook.side vs b = parts.high ++ (parts.after ++ plan.edge.suffix_) := by
    exact plan.right.trans ((congrArg (· ++ plan.edge.suffix_) parts.sourceR).trans
      (List.append_assoc ..))
  have a : previous l (Outlook.side us b) = plan.edge.prefix_ ++ parts.before := by
    rw [previous,one,List.length_append,←show parts.low.length = 2*l.toNat from parts.countL,
      Nat.add_sub_cancel,List.take_left]
  have c : following r (Outlook.side vs b) = parts.after ++ plan.edge.suffix_ := by
    rw [following,two,←show parts.high.length = 2*r.toNat from parts.countR,List.drop_left]
  refine ⟨?_,?_,?_⟩
  · rw [one,List.length_append,parts.countL]
    exact Nat.le_add_left _ _
  · rw [two,List.length_append,parts.countR]
    exact Nat.le_add_right _ _
  rw [a,c]
  simpa only [List.append_assoc] using plan.install parts.publish

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
