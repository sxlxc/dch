module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginScope
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationReplay
import Mathlib.Tactic

/-! Reconnecting the ordered publication stream preserves both directions of the spine and all crossing events. -/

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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open PhysMergerStep (stream)
private theorem relink_outer {l : DisjointCoreBack.Segment} (s : FreshSites l)
    {g : Heap} (i : ℕ) (j : Fin 10) (hj : j = 7 ∨ j = 8) :
    Fields g (s.link g) i (fun k => k = j) := by
  rw [FreshSites.link,BackPrep.linkHeap]
  split
  · exact .of_eq rfl
  intro row lk
  obtain ⟨q,rd,same⟩ := SpineFront.read_update lk s.plain.getLast? 1 (front s.crossing)
  obtain ⟨r,get,eq⟩ := SpineFront.read_update rd s.crossing.head? 0 (optPtr s.plain.getLast?)
  refine ⟨_,get,?_⟩
  rintro _ rfl
  rcases hj with rfl|rfl <;> simp [eq,same]


variable {w : SpineBack.Window} {scope : Margin.Scope job}

theorem Records.wingHandoff (c : Records q ctx)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (left : w.left = scope.l) (right : w.right = scope.r)
    (fresh : Extract.line ctx.archive w.fresh) :
    Handoff w scope.recorded root scope.ext c.plan.frame ∧
    ∀ᶠ t in levels, ScheduleAt c.plan.events t (painted t I K) (painted t J G) := by
  have remap {i : ℕ} {orig : TieBookWrapper.Row} {j : Fin 10}
      (hj : j = 7 ∨ j = 8) (rd : ctx.archive.lookup i = some orig) :
      ∃ final, c.plan.frame.lookup i = some final ∧ final j = orig j := by
    have batch := ctx.batch
    have inv := batch.after_.inventory
    have original : ctx.wire.heap.lookup i = some _ := (swapSplit inv.split).read
      (TieBookWrapper.rightRead inv.disjoint ((swapSplit batch.after_.eventFrame).read
        (TieBookWrapper.leftRead rd)))
    have middle := (batch.rows actual edit c.inputs (aux_in (.inl
      (Finmap.mem_of_lookup_eq_some rd)))).trans original
    obtain ⟨_,before,l⟩ := relink_outer c.west _ _ hj _ middle
    obtain ⟨_,after,r⟩ := relink_outer c.east _ _ hj _ before
    exact ⟨_,after,(r _ rfl).trans (l _ rfl)⟩
  refine ⟨⟨scope.saved.rootPtr,by rw [left];exact scope.saved.before,
    by rw [right];exact scope.saved.after,by rw [left,right];exact scope.cut.path,
    fresh.1.move (fun _ _ _ rd => remap (.inr rfl) rd),
    fresh.2.move (fun _ _ _ rd => remap (.inl rfl) rd)⟩,?_⟩
  filter_upwards [q.geo] with t geo
  exact geo.schedule.1

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
