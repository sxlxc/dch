module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinSpan
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReverseCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinRoute
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinChanges
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Lead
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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace OpenPin
open PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}


variable {lo hi : ℝ} {l r : List Loc}

theorem east_mem (span : Span x d t lo hi) (eq : x.lane (!d) = l ++ w::r)
    (seed : lo ≤ (w.eval t).1) (ge : (w.eval t).1 ≤ (v.eval t).1)
    (mv : v ∈ x.lane (!d)) (en : Enabled x v)
    (pos : (v.eval t).1 ∈ Ico lo hi) :
    v ∈ (w :: r.filter (visible x)).take capacity := by
  obtain ⟨ord,few⟩ := span
  rw [eq] at mv ord
  rcases List.mem_append.mp mv with hv|hv
  · exact (ge.not_gt ((List.pairwise_append.mp ord).2.2 _ hv _ List.mem_cons_self)).elim
  rcases List.mem_cons.mp hv with rfl|hv
  · exact List.mem_cons_self
  have ok : visible x v = true := decide_eq_true en
  obtain ⟨low,high,rfl⟩ := List.append_of_mem hv
  rw [capacity,List.take_succ_cons]
  apply List.mem_cons_of_mem
  rw [List.filter_append,List.filter_cons_of_pos ok]
  apply mem_take
  have on : low.filter (visible x) = low.filter (inside x t lo hi) := by
    apply List.filter_congr
    intro y my
    obtain ⟨step,rest⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
    have left := seed.trans (step _ (List.mem_append_left _ my)).le
    have right := ((List.pairwise_append.mp rest).2.2 _ my _ List.mem_cons_self).trans pos.2
    have hit : (y.eval t).1 ∈ Ico lo hi := ⟨left,right⟩
    simp only [visible,inside,hit,and_true]
  rw [on]
  rw [eq,List.filter_append,List.filter_cons,List.filter_append] at few
  split at few <;> simp only [List.length_append,List.length_cons] at few <;> omega

theorem west_mem (span : Span x d t lo hi) (eq : x.lane (!d) = l ++ w::r)
    (seed : hi ≤ (w.eval t).1)
    (ge : ∀ v ∈ x.lane (!d), hi ≤ (v.eval t).1 → (w.eval t).1 ≤ (v.eval t).1)
    (mv : v ∈ x.lane (!d)) (en : Enabled x v)
    (pos : (v.eval t).1 ∈ Ico lo hi) :
    v ∈ (w :: (l.filter (visible x)).reverse).take capacity := by
  obtain ⟨ord,few⟩ := span
  rw [eq] at mv ord
  have hit : v ∈ l := by
    rcases List.mem_append.mp mv with hv|hv
    · exact hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact (pos.2.not_ge seed).elim
    exact (pos.2.not_ge (seed.trans ((List.pairwise_cons.mp
      (List.pairwise_append.mp ord).2.1).1 _ hv).le)).elim
  have ok : visible x v = true := decide_eq_true en
  obtain ⟨low,high,rfl⟩ := List.append_of_mem hit
  rw [capacity,List.take_succ_cons]
  apply List.mem_cons_of_mem
  rw [List.filter_append,List.filter_cons_of_pos ok,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.singleton_append]
  apply mem_take
  have on : high.filter (visible x) = high.filter (inside x t lo hi) := by
    apply List.filter_congr
    intro y my
    have a := List.pairwise_append.mp ord
    have left := pos.1.trans ((List.pairwise_cons.mp (List.pairwise_append.mp a.1).2.1).1 _ my).le
    have right : (y.eval t).1 < hi := by
      apply lt_of_not_ge
      intro h
      have yw := a.2.2 y (by simp [my]) w List.mem_cons_self
      exact yw.not_ge (ge _ (by simp [eq,my]) h)
    have hit : (y.eval t).1 ∈ Ico lo hi := ⟨left,right⟩
    simp only [visible,inside,hit,and_true]
  rw [List.length_reverse,on]
  rw [eq,List.filter_append,List.filter_append,List.filter_cons] at few
  split at few <;> simp only [List.length_append,List.length_cons] at few <;> omega

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
