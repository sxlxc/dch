module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Execute
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Cost
public import DCH.Unified.Merger.TwoPhaseEngine.EngineJournal
public import DCH.Unified.Merger.TwoPhaseEngine.FrontBudget
import Mathlib.Tactic

/-! Price the actual worklist, including trims and the column tree. -/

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
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

open Start.Refinement (First preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical

variable {first : First a target elapsed τ}

def damage (job : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  Launch.drop job τ ∅ ∅ 0

def untouched (job : Work root I J K G u b flip p xs h f src out) :=
  archiveReserve (job.data.both.filter fun z => z.owner.isNone)

/-- The site, cost, and register witnesses may all change with the
perturbation. Finitely many values of the phase decrease suffice. -/
private theorem finite_damage (job : Work root I J K G u b flip p xs h f src out)
    (legal : J.Legal) :
    ∀ᶠ τ in levels, ∀ m, (∀ᶠ σ in levels, m ≤ damage job σ) → m ≤ damage job τ := by
  let N := (J.left.length + J.right.length + 4)*3
  have small : ∀ᶠ τ in levels, damage job τ ≤ N := by
    filter_upwards [TieBookWrapper.padded legal G] with τ pad
    have size : (oldInner job τ).card ≤ J.left.length + J.right.length + 4 := by
      apply (List.toFinset_card_le _).trans
      have l : (painted τ J G).left.length = J.left.length+4 := pad.left
      have r : (painted τ J G).right.length = J.right.length+4 := pad.right
      cases b <;> simp [Inputs.side] <;> omega
    apply le_trans _ (Nat.mul_le_mul_right 3 size)
    unfold damage Launch.drop
    calc
      _ ≤ ∑ _v ∈ oldInner job τ, 3 := by
        apply Finset.sum_le_sum
        intro v _
        unfold phaseDrop
        apply (Nat.sub_le _ _).trans
        cases phase (oldInner job τ) (oldOuter job τ) ∅ v <;> simp [DCH.Merger.Phase.credit]
      _ = _ := by simp
  have all : ∀ᶠ τ in levels, ∀ m : Fin (N+1),
      (∀ᶠ σ in levels, m.val ≤ damage job σ) → m.val ≤ damage job τ := by
    refine eventually_all.mpr fun m => ?_
    by_cases h : ∀ᶠ τ in levels, m.val ≤ damage job τ
    · exact h.mono fun _ h _ => h
    exact Eventually.of_forall fun _ hh => (h hh).elim
  filter_upwards [all] with τ tests
  intro m h
  obtain ⟨_,lo,hi⟩ := (h.and small).exists
  exact tests ⟨m,Nat.lt_succ_of_le (lo.trans hi)⟩ h

def Current (job : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  ∀ {k c rows}, Launch.Charge job k c job.sites rows →
    k + archiveReserve rows ≤ archiveReserve job.sites + c * (1 + xs.length + damage job τ)

theorem current (job : Work root I J K G u b flip p xs h f src out) (legal : J.Legal) :
    ∀ᶠ τ in levels, Current job τ := by
  filter_upwards [finite_damage job legal] with τ small
  intro k c rows charge
  by_contra h
  have more : ∀ᶠ σ in levels, damage job τ + 1 ≤ damage job σ := by
    filter_upwards [charge] with σ pay
    by_contra! gt
    apply h
    exact (pay ∅ ∅ 0).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_of_lt_succ gt) _)) _)
  exact Nat.not_succ_le_self _ (small _ more)

theorem initial_reserve (job : Work root I J K G u b flip p xs h f src out) :
    archiveReserve job.sites + untouched job ≤ job.x.reserve +
      (SpineFront.C_front * (1+xs.length) + Opening.surcharge job.m) := by
  obtain ⟨_,_,_,eq,_,_,_,order,_⟩ := job.ordered.exists
  have exactBill := order.bill
  rw [eq] at exactBill
  have bill := (front_open_budget job.post (k:=0) (extra:=0) eq order (by omega)).1
  unfold untouched Work.sites
  omega

theorem rows_le (first : First a target elapsed τ) : first.rows.length ≤ 24 := by
  have h := first.pass.origins.length_eq
  have len : job.sites.length ≤ 24 := by
    rw [Work.sites,List.length_map]
    exact (first.pass.order.aligned.length_eq.symm.trans_le
      (first.pass.ctx.aligned.length_eq.trans_le first.pass.ctx.small))
  rw [←first.pass.records]
  apply le_trans _ (h.symm.trans_le len)
  generalize first.pass.plans = plans
  induction plans with
  | nil => simp
  | cons plan ps ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have one : plan.rows.length ≤ 1 := by
      cases plan with
      | probe => exact le_rfl
      | reverse z => cases z <;> simp [Refresh.Parcel.rows]
    omega

theorem bands_le (first : First a target elapsed τ) :
    (Reverse.bands first).length ≤ 72 + 2 * first.pass.picked := by
  have length : (first.reports.flatMap Prod.snd).length = first.pass.picked := by
    rw [first.ordered.sweep.decisions,Refine.decisions,List.length_flatMap]
  rw [←length]
  exact (Refresh.stack_bound first.pass.ctx first.pass.aligned first.ordered.sweep.reports).1


end DCH.Unified.Merger.PhysMergerFinal.Finish
