module
public import DCH.Unified.Merger.PhysMergerStep.Patch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Opening SideQueue CutList RetireQueue SearchBounds
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

private theorem entries_le (xs : List SiteData) :
    (xs.map fun z => z.entries.length).sum ≤ (xs.map fun z => z.inner.length).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons z _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by simp [SiteData.entries]) ih

private theorem filtered (xs : List SiteData) (p : SiteData → Bool) :
    DisjointCore.slots (xs.filter p) ≤ DisjointCore.slots xs := by
  induction xs with
  | nil => exact le_rfl
  | cons z _ ih =>
    rw [List.filter_cons]
    split <;> simp only [DisjointCore.slots,List.length_cons,List.map_cons,List.sum_cons] at * <;>
      omega

variable (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
include out

theorem scanned_moves : m ≤ 4 * DisjointCore.slots (side zs (!b)) ∧
    DisjointCore.slots (side zs (!b)) ≤ 256 * volume I := by
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.edit.edit.routed.result
  obtain ⟨_,logic⟩ := out.edit.edit.edit.history.1
  constructor
  · have := out.batch.bound
    have := entries_le (side zs (!b))
    unfold DisjointCore.slots
    omega
  have sub : DisjointCore.slots (side zs (!b)) ≤ DisjointCore.slots zs := by
    unfold side DisjointCore.slots
    rw [List.length_map,List.map_map]
    exact filtered _ _
  have perm : DisjointCore.slots zs = DisjointCore.slots (queueSites x v) := by
    unfold DisjointCore.slots
    rw [route.order.length_eq,(route.order.map _).sum_eq]
  refine sub.trans (perm.le.trans (le_trans ?_ logic.capacity))
  unfold queueSites DisjointCore.slots
  rw [List.length_map,List.map_map]
  exact filtered _ _

/-- The retired archive can be spent only once. This identity keeps
its release costs and the increase in splitter potential separate. -/
theorem scanned_reserve :
    archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve ys + archiveReserve (side zs b) = x.reserve + surcharge m := by
  rw [out.reserve,←out.edit.station.balance]
  ac_rfl

theorem scanned_payment_iff (work C : ℕ) (consumed : Finset Point) :
    work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve ys ≤ x.reserve + extra_core * consumed.card + C * (1+xs.length) ↔
    work + surcharge m ≤ archiveReserve (side zs b) + extra_core * consumed.card +
      C * (1+xs.length) := by
  have := scanned_reserve out
  omega

theorem scanned_surcharge : surcharge m ≤ C_win_res * ((DisjointCore.slots (side zs (!b)) + 33) / 34) := by
  have bound := (scanned_moves out).1
  have moves : m ≤ 136 * ((DisjointCore.slots (side zs (!b)) + 33) / 34) := by omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ Opening.move_rate)
  simp only [surcharge,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ moves)

end DCH.Unified.Merger.PhysMergerStep
