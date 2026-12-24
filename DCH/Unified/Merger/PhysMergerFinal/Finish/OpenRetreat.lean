module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestClosed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenStations
import Mathlib.Tactic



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

namespace Excursion
open Cursor
variable {T S : Finset Point} {H : Finset Shortcut}
  {x : Data} {d : Bool} {j q u v : Loc}
  {l : ℝ}

theorem catch_edge (br : Bracket τ T u v l)
    (model : Cursor.Model x d τ T H) (mq : q ∈ x.lane d)
    (one : Cursor.Marked false T H 1 (v.eval τ) (q.eval τ)) :
    (q.eval τ).1 ≤ l := by
  refine le_trans ?_ br.col.1
  rcases one.2 with stop|⟨xs,len,_,all⟩
  · simpa only [Cursor.along,Bool.false_eq_true,ite_false,neg_le_neg_iff] using
      stop _ (mem_upperChain.mpr br.edge.1)
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp len
  have lt := (all z (by simp)).2.1.trans_le (all z (by simp)).2.2
  simp only [Cursor.along,Bool.false_eq_true,ite_false,neg_lt_neg_iff] at lt
  exact le_of_not_gt fun bad => lt.not_ge (br.edge.2.2.2 _ (model.vertex mq) bad)

theorem catch_span (i : SiteEnd S T H) (pos : (q.eval τ).1 ≤ l)
    (bound : DCH.Merger.closedColumns (UpperChain (discretize T H)) i.point.1 l ≤ 32)
    (rest : Cursor.Marked false T H 33 (q.eval τ) (j.eval τ)) :
    (j.eval τ).1 ≤ i.point.1 := by
  rcases rest.2 with stop|⟨xs,len,pw,all⟩
  · have left := Historical.endpoint_mem i
    rw [discretize_exact] at left
    obtain ⟨z,mem,lo⟩ := (closure_iff_roof.mp (mem_clippedRegion.mp left).1).1.1
    refine le_trans ?_ lo
    simpa only [Cursor.along,Bool.false_eq_true,ite_false,neg_le_neg_iff] using stop z mem
  by_contra! ht
  rw [DCH.Merger.closedColumns,List.countP_eq_length_filter] at bound
  have nd : xs.Nodup := pw.imp fun lt eq => lt.ne (congrArg (Cursor.along false) eq)
  have small : xs.length ≤ 32 := by
    refine Nat.le_trans (nd.length_le_of_subset ?_) bound
    intro z mz
    obtain ⟨clip,lo,hi⟩ := all z mz
    simp only [Cursor.along,Bool.false_eq_true,ite_false,neg_lt_neg_iff,neg_le_neg_iff] at lo hi
    refine List.mem_filter.mpr ⟨mem_upperChain.mpr ?_,decide_eq_true ?_⟩
    · simpa only [upperVertices,discretize_exact,ClippedChain] using clip
    exact ⟨ht.le.trans hi,lo.le.trans pos⟩
  omega

end Excursion
end DCH.Unified.Merger.PhysMergerFinal.Finish
