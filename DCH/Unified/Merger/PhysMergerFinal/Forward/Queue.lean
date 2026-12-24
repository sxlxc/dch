module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Access
import Mathlib.Tactic

/-! A temporary splitter for the clear columns of the edited lane fits
inside the original per-site reserve, including all prepass allocations. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Launch (oldInner edited family)
open Refine (LaneAccess Job Straddles occupancy probes)
open Mixed.Sweep (Item)
open Refresh (Packet Parcel Former Aligned Task)
open Cursor (along)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params} {a : Enclosed w t}
  {g : Heap} {plans : List (Packet w τ)} {prior : List (Former w τ)} {j : Task w τ}


open SplitterFast (fastSplitter)

private theorem room {C n m k z : ℕ} (positive : 0 < n)
    (occ : m ≤ 43*n) (count : k ≤ 17*n) :
    2*((6+C)*m + 6 + C*m + 9*k + 9) + 2*(z+104) ≤
      ((6+C)*1280 + C*1280 + 4623)*(n+z) := by
  rw [Nat.add_mul _ 4623,Nat.add_mul _ (C*1280),Nat.mul_assoc,Nat.mul_assoc C]
  have lo : m+m ≤ 1280*(n+z) := by omega
  have u := Nat.mul_le_mul_left (6+C) lo
  have v := Nat.mul_le_mul_left C lo
  rw [Nat.mul_add] at u v
  omega

theorem budget (ready : Refresh.Ready a g τ j) :
    Budget (xs.length+104) (Item.stationary j (occupancy [j] [])) ≤ itemRate * (volume I+xs.length) := by
  have len := ready.length
  have count := ready.count
  have pos : 0 < volume I := by unfold volume;omega
  have occ : occupancy [j] [] ≤ 43 * volume I := by
    simp only [occupancy,List.map_cons,List.map_nil,List.append_nil,DisjointCore.slots,
      List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
    omega
  rw [Budget,Item.extra,Refine.peak,Finmap.keys_empty,Finset.card_empty,Nat.zero_add]
  exact room (C:=fastSplitter.C) (m:=occupancy [j] []) (n:=volume I)
    (k:=probes [j]) (z:=xs.length) pos occ count

private theorem emptyRoom (C n z : ℕ) (pos : 0 < n) :
    2*0 + 2*(z+104) ≤ ((6+C)*1280 + C*1280 + 4623)*(n+z) := by
  rw [Nat.add_mul _ 4623]
  omega

theorem reserve (al : Aligned a g τ prior plans) :
    ((plans.flatMap Parcel.items).map (Budget (xs.length+104))).sum ≤
      prior.length * (itemRate * (volume I + xs.length)) ∧
    (plans.flatMap Parcel.items).length ≤ prior.length := by
  induction al with
  | nil => simp
  | @cons band plan bs ps head tail ih =>
    have le : (plan.items.map (Budget (xs.length+104))).sum ≤ itemRate * (volume I + xs.length) ∧
        plan.items.length ≤ 1 := by
      cases plan with
      | reverse o =>
        cases o with
        | none => simp [Parcel.items]
        | some z =>
          refine ⟨?_,le_rfl⟩
          simp only [Parcel.items, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero,Budget,Item.extra]
          have pos : 0 < volume I := by unfold volume;omega
          exact emptyRoom fastSplitter.C _ _ pos
      | probe j =>
        have r : Refresh.Ready a g τ j := head.1
        exact ⟨by simpa only [Parcel.items,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
          using budget r,le_rfl⟩
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (bs.length * _),List.length_append]
    exact ⟨Nat.add_le_add le.1 ih.1,by omega⟩

def fullPrice (n picked : ℕ) := charge (n+104) 24 picked

theorem space (ctx : Stage2Input τ (frontSource w.post))
    (al : Aligned a g τ ctx.w.faces.part.live.bands plans) :
    ((plans.flatMap Parcel.items).map (Budget (xs.length+104))).sum ≤ 24*itemRate*(volume I + xs.length) ∧
    ∀ picked, charge (xs.length+104) (plans.flatMap Parcel.items).length picked ≤ fullPrice xs.length picked := by
  have small : ctx.w.faces.part.live.bands.length ≤ 24 := ctx.aligned.length_eq.trans_le ctx.small
  obtain ⟨sz,len⟩ := reserve al
  rw [Nat.mul_assoc]
  exact ⟨sz.trans (Nat.mul_le_mul_right _ small),
    fun _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (len.trans small)) _)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
