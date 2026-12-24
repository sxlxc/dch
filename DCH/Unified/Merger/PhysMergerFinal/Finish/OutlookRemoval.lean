module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookInventory
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexCore
import Mathlib.Tactic

/-! A cut disappears from the new data exactly when the preparation removes its cells. -/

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


namespace Outlook
open Stationary (Assessed)
open Shorten (action revise reviseSide revised move)
open Tip (Register)
open Retiring (selected surviving Chosen Choice toRetire)
variable {d e : Bool} {ls rs bank : Tip.Register}
  {c z : Cut} {x : Data} {i : ℕ} {g : Heap}

private theorem vanish (checked : Assessed job e bank) (hit : bank 0 = .ptr c.addr)
    (eq : action job.data b e (scratch bank) c = none) : bank 5 = .ptr c.addr := by
  obtain ⟨z,l,r,v,_,_,_,place,one,more,out,_⟩ := checked.hit _ hit
  rw [out]
  apply ite_eq_right
  intro long
  have ne := more.mpr long
  have diff : (scratch bank).reg 1 ≠ (scratch bank).reg 2 := ne
  rw [action,ite_eq_right diff,Option.map_eq_none_iff] at eq
  have bad := List.find?_eq_none.mp eq _ place.live
  simp [scratch,one] at bad

theorem disappears (old : SpineFront.HistoricalTips job.x I K b)
    (left : Assessed job false ls) (right : Assessed job true rs)
    (m : c ∈ job.data.cuts d) :
    reviseSide job.data b (scratch ls) (scratch rs) d c = none ↔
      c.addr ∈ toRetire b d ls rs := by
  by_cases side : d = b
  case neg => simp [reviseSide,toRetire,side]
  subst d
  rw [toRetire,ite_eq_left rfl]
  constructor
  · intro eq
    simp only [reviseSide,ite_true,revise,show (scratch ls).reg = ls from rfl,
      show (scratch rs).reg = rs from rfl] at eq
    split_ifs at eq with west east
    · simp [Tip.picked,vanish left west eq]
    · have no : ls 5 = .nil := by
        rcases (selected left).1 with off|⟨j,hj⟩
        · exact off
        exact Word.noConfusion (east.symm.trans (excludes old left right
          ((selected left).2 _ hj).1))
      simp [Tip.picked,no,vanish right east eq]
  intro mem
  by_contra hit
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hit
  obtain ⟨l,r⟩ := safe old left right m hz
  unfold Tip.picked at mem
  split at mem
  next h => exact l (by rw [h,List.mem_singleton.mp mem])
  next h _ => exact r (by rw [h,List.mem_singleton.mp mem])
  contradiction

def cutCode (a : Cut) := (a.addr,a.left.cache,a.right.cache)

theorem remaining_order (_old : SpineFront.HistoricalTips job.x I K b)
    (left : Assessed job false ls) (right : Assessed job true rs)
    (g : Heap) (d : Bool) :
    (remaining g job ls rs d).map cutCode =
      ((surviving job d).map cutCode).filter (fun v => decide (v.1 ∉ toRetire b d ls rs)) := by
  have source : (surviving job d).map cutCode = (job.data.cuts d).map cutCode := by
    have eq := congrArg (List.map (fun t : ℕ × Loc × Loc => (t.1,t.2.1.cache,t.2.2.cache)))
      (job.post.model.retained d).symm
    rw [List.map_map,List.map_map] at eq
    exact eq
  rw [source,remaining,List.map_map]
  have none : toRetire b d ls rs = [] := by
    simp [toRetire,Tip.picked,left.nil,right.nil]
  rw [none]
  simp only [List.not_mem_nil,not_false_eq_true,decide_true,List.filter_true]
  rfl

end Outlook

end DCH.Unified.Merger.PhysMergerFinal.Finish
