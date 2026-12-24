module
public import DCH.Unified.Merger.TwoPhaseEngine.Source
public import DCH.Merger.ReestablishPatchCrossings
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open ArchiveWindow ArchiveOrder CertificateEventDelta

/-- Construct the archive window without choosing a second copy of the guards. -/
def Slab.window (a : Slab τ scan) :
    ArchiveWindow ((painted τ J G).side (!b)).toFinset ((painted τ I K).side b).toFinset
      ((painted τ J G).side b).toFinset (scan.x.family τ b) (scan.x.family τ (!b)) :=
  ⟨_,_,_,_,a.w.pair.archive,a.w.faces.part,a.w.pair.back,a.view,_,_,a.fr,a.w.faces.domains,
    (History.cursor (upperChain_increasing _) a.view.old.1).some⟩

theorem Slab.complete (a : Slab τ scan) :
    ∃ arr limit, a.w.faces.part.Complete a.view a.w.pair.back arr a.window.back
      (storedRows (UpperChain ((painted τ J G).side b).toFinset) rfl)
      (scan.lo.eval τ) (scan.hi.eval τ) 125 limit ∧
      a.window.entryWork + limit ≤ a.window.oldBank 125 + fee 125 xs.length := by
  obtain ⟨arr,limit,_,_,run,price⟩ := a.window.complete 125 le_rfl
  have len : a.window.view.fresh.length = xs.length := by
    change a.view.fresh.length = _
    rw [a.fresh];simp [packet]
  rw [len] at price
  exact ⟨arr,limit,run,price⟩

/-- A single plan supplies the ordered writes, both archive directions,
the local event differences and the balanced publication bound. -/
theorem Slab.plan (a : Slab τ scan) :
    ∃ plan : a.window.Plan 125,
      (∃ ops, ops.all allowed ∧ writes ops = plan.raw.length ∧
        execute ops none [] = some (none,plan.raw.reverse) ∧
        (Fusion.scanBands plan.raw.reverse).2 = interiorBands plan.raw) ∧
      ((crossingPoints a.w.pair.archive).toFinset \ (crossingPoints plan.forward).toFinset =
        plan.patch.old.localPart.live.rightCrossings.toFinset \
          plan.patch.window.live.rightCrossings.toFinset) ∧
      ((crossingPoints plan.forward).toFinset \ (crossingPoints a.w.pair.archive).toFinset =
        plan.patch.window.live.rightCrossings.toFinset \
          plan.patch.old.localPart.live.rightCrossings.toFinset) ∧
      plan.traversal + plan.publication + (386*plan.raw.length+13) + 388*plan.bank ≤
        388*a.window.oldPotential 125 + 511384*xs.length + 4500000 := by
  obtain ⟨plan⟩ := a.window.plan 125 le_rfl
  obtain ⟨ops,stack,ok,len,run,rfl,scanEq⟩ := ArchiveOrder.scan plan.pass
  have paid := plan.with_packing (a.aligned.length_eq.trans_le (a.small.trans (by decide)))
  have size : a.window.view.fresh.length = xs.length := by
    change a.view.fresh.length = _
    rw [a.fresh];simp [packet]
  rw [size] at paid
  exact ⟨plan,⟨ops,ok,len,run,scanEq⟩,plan.patch.local_differences.1,
    plan.patch.local_differences.2,paid⟩

end DCH.Unified.Merger.TwoPhaseEngine
