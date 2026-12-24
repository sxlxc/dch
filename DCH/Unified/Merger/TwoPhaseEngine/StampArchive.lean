module
public import DCH.Unified.Merger.TwoPhaseEngine.StampTransfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront
open DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter SideQueue Opening SpineCore
open SplitterFast (fastSplitter)
open scoped Classical

namespace Stamp

/-- The initial tree builder permits all red and all blue inspections. -/
def FreshArchive (x : Data) :=
  ∀ z ∈ x.both, z.keys.length = z.inner.length ∧
    fastSplitter.closed z.handle z.entries (CertRefine.SplitterIO.allBoth _)
      z.splitterPhi z.storage

/-- The rays tested by the guards belong to the site's own side. The opposite
set and its shortcut family can change when a stationary site is reopened. -/
def GuardedArchive (x : Data) (I : Inputs) (K : Finset Point) :=
  ∀ᶠ τ in levels, ∀ sd, ∀ z ∈ x.archive sd, z.owner = none →
    ∀ T H, Guards τ ((painted τ I K).side sd).toFinset T H z

theorem FreshArchive.guards {x : Data} {I : Inputs} {K : Finset Point}
    (fresh : FreshArchive x) : GuardedArchive x I K := by
  apply Filter.Eventually.of_forall
  intro τ sd z mz _ T H
  obtain ⟨n,tree⟩ := fresh z (both_mem mz)
  exact Guards.fresh tree n

/-- Guard information and the rest of the representation use the very same
site records, physical heap, placement table and potential. -/
structure GuardedRep (d : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (u : Name) (k : ℕ) (h : Heap) : Prop where
  layout : ∃ x base tab g, LiveGraph x r base g tab ∧ Logical x I K u ∧ Bases d I x g ∧
    k = charge I x ∧ SpineOverlay x g h ∧ h.lookup r = some (headerRow x) ∧ GuardedArchive x I K

theorem GuardedRep.spine {d : Directory} {r k : ℕ} {I : Inputs} {K : Finset Point}
    {u : Name} {h : Heap} (rep : GuardedRep d r I K u k h) :
    SpineCoreRep d r I K u k h := by
  obtain ⟨x,base,tab,g,live,logic,dir,cost,overlay,top,_⟩ := rep.layout
  exact ⟨x,base,tab,g,live,logic,dir,cost,overlay,top⟩

variable {n : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {scan : StageSource n I J K G b flip p xs f}

/-- A single guard invariant on the old archive supplies the history needed
for ordered opening and the guard tests for each still-closed splitter. -/
theorem GuardedArchive.opening (initial : GuardedArchive scan.x I K)
    (change : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ (e : EngineInput τ scan) {v y hist m gone}, OpenOrder e v y hist m gone →
      OpeningHistory τ e.w.faces.part.live (hist.map Prod.snd) ∧
      ∀ z ∈ stream false hist, z.closed = true →
        Guards τ ((painted τ J G).side (!b)).toFinset
          ((painted τ J G).side b).toFinset (scan.x.family τ b) z := by
  filter_upwards [initial,change.geometry] with τ guards step
  intro e v y hist m gone order
  have same := CutList.ticket_other step.1 (by simp : (!b) ≠ b)
  constructor
  · apply order.guard_history
    rw [same]
    exact fun z mz plain => guards _ z mz plain _ _
  rw [same]
  exact fun _ mz closed => order.retained_guards
    (fun z mem plain => guards _ z mem plain _ _) mz closed

end Stamp

end DCH.Unified.Merger.TwoPhaseEngine
