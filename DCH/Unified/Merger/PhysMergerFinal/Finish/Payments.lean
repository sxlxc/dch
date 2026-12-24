module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Transactions
import Mathlib.Tactic

/-! Charge both the launch scans and the indexed reverse search against
the same selection-independent column potential. -/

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

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

def startPotential (job : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  columnPotential (oldInner job τ) (oldOuter job τ)

def endPotential (job : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  columnPotential (oldInner job τ) (edited job τ)

theorem damage_bound (first : First a target elapsed τ) :
    damage job τ + endPotential job τ ≤ startPotential job τ + 3*xs.length := by
  let S := oldInner job τ
  let V := oldOuter job τ
  let T := edited job τ
  have shrink : upperClosure T ⊆ upperClosure V := first.pass.ctx.fr.shrink
  have same : (∑ z ∈ S, (phase S T ∅ z).credit 0) + damage job τ =
      ∑ z ∈ S, (phase S V ∅ z).credit 0 := by
    unfold damage Launch.drop
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    exact Nat.add_sub_of_le (phase_not_increased ∅ ∅ 0 shrink (by simp) z hz)
  have other := settle_edited (S:=S) first.pass.ctx.fr.edit shrink ∅ ∅ ∅ 0 (by simp)
  rw [first.pass.ctx.fresh] at other
  simp only [DisjointCoreFront.packet,List.length_map,Finset.empty_inter,Finset.sum_empty,
    Nat.add_zero] at other
  change (∑ z ∈ T, (phase T S ∅ z).credit 0) ≤
    (∑ z ∈ V, (phase V S ∅ z).credit 0)+3*xs.length at other
  change damage job τ + certificatePotential S T ∅ ∅ 0 ≤
    certificatePotential S V ∅ ∅ 0 + 3*xs.length
  unfold certificatePotential
  omega

def openingRate := (1+MergerReplace.oracleCost)*prepareRate
def pointRate := openingRate + Reverse.Indexed.columnRate

private theorem mixed_price {rows ys : List SiteData} {cost tested picked : ℕ}
    (led : Mixed.Ledger rows ⟨[],ys,tested,picked⟩ cost) (small : rows.length ≤ 24) :
    TreeBill (archiveReserve rows) (archiveReserve ys) cost
      (Mixed.price*(120+10*picked) + C_slice*tested + 1) := by
  obtain ⟨ops,tr,fees,len,bill⟩ := led.paid
  have step := tr.bounded (b:=Mixed.price) (fun op m => (fees op m).le)
  have cap := Nat.mul_le_mul_left Mixed.price (show ops.length ≤ 120+10*picked by
    simp only at len
    omega)
  simp only [TreeBill] at step bill ⊢
  omega

def firstPrice (n m picked : ℕ) :=
  (1+MergerReplace.oracleCost)*(SpineFront.C_front*(1+n) + Opening.surcharge m) +
    openingRate*(1+4*n) + Mixed.price*(120+10*picked) +
    2*Wide + 18 + C_col_free*(3+n) + 6172 + 74*picked + Forward.fullPrice n picked

theorem first_charge (first : First a target elapsed τ) (now : Current job τ) :
    TreeBill job.x.reserve (archiveReserve first.pass.parked + untouched job)
      (elapsed + openingRate * endPotential job τ)
      (firstPrice xs.length job.m first.pass.picked + C_slice * first.pass.tested +
        openingRate * startPotential job τ) := by
  have init := TreeBill.weighted (w:=0) (p:=job.x.reserve)
    (q:=archiveReserve job.sites + untouched job) (by rw [Nat.zero_add];exact initial_reserve job)
  have prepared := TreeBill.weighted (now first.prepared.price)
  have sweep := mixed_price first.pass.ledger (rows_le first)
  have total := init.seq ((prepared.seq sweep).frame (untouched job))
  have shift := Nat.mul_le_mul_left openingRate (damage_bound first)
  have budget := first.price
  have pass := first.pass.paid
  rw [extras,(frontSource job.post).patch.length] at pass
  rw [←Nat.add_assoc 1 2,show 1+2=3 from rfl] at pass
  have prepared_eq : (1+MergerReplace.oracleCost) * (prepareRate*(1+xs.length+damage job τ)) =
      openingRate*(1+xs.length+damage job τ) := (Nat.mul_assoc _ _ _).symm
  rw [prepared_eq] at total
  simp only [TreeBill,firstPrice,Nat.mul_add openingRate] at total shift ⊢
  rw [Nat.mul_left_comm openingRate 3] at shift
  rw [Nat.mul_left_comm openingRate 4]
  omega

namespace Passage

def phasePrice (n m picks : ℕ) :=
  firstPrice n m picks + 20*(2*picks) + 350*(72+2*picks) + 529 +
    Reverse.Indexed.unitFee * (72+2*picks+n+1)

theorem charged (d : Passage first s y events div initial final work) (now : Current job τ) :
    TreeBill job.x.reserve
      (archiveReserve d.result.sw.edit + (archiveReserve first.pass.parked + untouched job))
      (elapsed + 1 + (work - d.result.normalizeCost - 1) + pointRate * endPotential job τ)
      (phasePrice xs.length job.m first.pass.picked + C_slice * first.pass.tested +
        pointRate * startPotential job τ) := by
  have left := first_charge first now
  have right := d.result.amortized d.taken.shelf
  have cost := d.price
  have size := bands_le first
  have len : (Reverse.bands first).length = first.entries.length := by
    simpa [Reverse.bands] using first.ordered.fit.length_eq
  have count := first.pass.short
  have cap := (Reverse.Indexed.fee_le (Reverse.bands first).length xs.length).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right size _) _))
  simp only [TreeBill,phasePrice,pointRate,startPotential,endPotential,oldOuter,Nat.add_mul,
    Nat.mul_add (1+MergerReplace.oracleCost),sorting,Nat.mul_zero] at left right cost ⊢
  omega

end Passage


end DCH.Unified.Merger.PhysMergerFinal.Finish
