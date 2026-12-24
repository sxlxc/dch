module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Payments
import Mathlib.Tactic

/-! The paused rows and the newly built rows exhaust the woven archive. -/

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

def columns (I : Inputs) := columnPotential I.left.toFinset I.right.toFinset

theorem start_columns {q : Point} {L : List Point}
    (step : PosState.TicketStep (painted τ I K) b q L (painted τ J G)) :
    startPotential job τ = columns (painted τ I K) := by
  unfold startPotential oldInner oldOuter columns
  rw [←step.result]
  cases b
  · exact columnPotential_swap ..
  · rfl

theorem end_columns : endPotential job τ = columns (painted τ J G) := by
  unfold endPotential oldInner edited columns
  cases b
  · exact columnPotential_swap ..
  · rfl

namespace Passage

theorem parked (d : Passage first s y events div initial final work) :
    d.result.sw.zs.reverse.Perm first.pass.parked := by
  rw [d.result.stationary]
  exact (List.reverse_perm _).trans first.ordered.parked

theorem archive (d : Passage first s y events div initial final work) :
    archiveReserve (d.result.fresh.map Prod.snd) =
      archiveReserve d.result.sta + archiveReserve d.result.edit := by
  have eq := (d.result.weave.1.perm.map siteReserve).sum_eq
  rw [List.map_append,List.sum_append] at eq
  exact eq

def formula (a b c d e f g h i α n m p : ℕ) :=
  a*(b*(1+n)+c*(d*m)) + e*(1+4*n) + f*(120+10*p) +
    2*g + 18 + h*(3+n) + 6172 + 74*p + α*((1+(n+104))*24+p) + 20*(2*p) + 350*(72+2*p) + 529 +
    i*(72+2*p+n+1)

private theorem coeff (a b c d e f g h i α j n m p : ℕ) :
    j*(1+n) + formula a b c d e f g h i α n m p ≤
    (formula a b c d e f g h i α 1 1 1 + j)*(1+n+m+p) := by
  unfold formula
  ring_nf
  omega

private theorem formula_eq (n m p : ℕ) :
    phasePrice n m p =
      formula (1+MergerReplace.oracleCost) SpineFront.C_front rate_sp SplitterFast.K_step
        openingRate Mixed.price Wide C_col_free Reverse.Indexed.unitFee Forward.extraRate n m p := by
  unfold formula phasePrice firstPrice Opening.surcharge
  rfl

private theorem scaled (a b c d e f g h i α j : ℕ) (price : ℕ → ℕ → ℕ → ℕ)
    (eq : ∀ n m p, price n m p = formula a b c d e f g h i α n m p) :
    ∃ r, ∀ n m p, j*(1+n) + price n m p ≤ r*(1+n+m+p) := by
  refine ⟨formula a b c d e f g h i α 1 1 1 + j, fun n m p => ?_⟩
  rw [eq n m p]
  exact coeff a b c d e f g h i α j n m p

theorem linear_spec :
    ∃ r, ∀ n m p, Start.fullRate*(1+n) + phasePrice n m p ≤ r*(1+n+m+p) :=
  scaled (1+MergerReplace.oracleCost) SpineFront.C_front rate_sp SplitterFast.K_step
    openingRate Mixed.price Wide C_col_free Reverse.Indexed.unitFee Forward.extraRate Start.fullRate phasePrice formula_eq

def baseRate := linear_spec.choose

def normRate := (1+MergerReplace.oracleCost)*(Normal.unitPrice*74+11)+1
def linearRate := baseRate + normRate

theorem normalized (d : Passage first s y events div initial final work) :
    TreeBill (archiveReserve d.result.sw.edit + (archiveReserve first.pass.parked + untouched job))
      (archiveReserve (d.result.fresh.map Prod.snd) + untouched job) (d.result.normalizeCost + 1)
      (normRate * (1 + xs.length + job.m + first.pass.picked)) := by
  have count := d.result.count
  have bound := bands_le first
  have cells : d.result.sw.zs.reverse.length + d.result.sw.edit.length ≤
      74*(1 + xs.length + job.m + first.pass.picked) := by omega
  have cap := Nat.mul_le_mul_left Normal.unitPrice cells
  have eq : archiveReserve d.result.sw.zs.reverse = archiveReserve first.pass.parked :=
    (d.parked.map siteReserve).sum_eq
  have price := d.result.normal.cost
  rw [eq] at price
  have unit : d.result.normalizeCost + archiveReserve (d.result.fresh.map Prod.snd) ≤
      (archiveReserve d.result.sw.edit + archiveReserve first.pass.parked) +
        (Normal.unitPrice*74+11)*(1 + xs.length + job.m + first.pass.picked) := by
    rw [d.archive,Nat.add_mul,Nat.mul_assoc Normal.unitPrice]
    omega
  have paid := (TreeBill.weighted unit).frame (untouched job)
  rw [←Nat.add_assoc (archiveReserve _),normRate,Nat.add_mul,
    Nat.mul_assoc (1+MergerReplace.oracleCost)]
  unfold TreeBill at paid ⊢
  omega

theorem phasePrice_le (n m p : ℕ) :
    Start.fullRate*(1+n) + phasePrice n m p ≤ baseRate*(1+n+m+p) :=
  linear_spec.choose_spec n m p

theorem linear (d : Passage first s y events div initial final work)
    (now : Current job τ) {q : Point} {L : List Point}
    (step : PosState.TicketStep (painted τ I K) b q L (painted τ J G)) :
    TreeBill job.x.reserve (archiveReserve (d.result.fresh.map Prod.snd) + untouched job)
      (frontTime xs + (elapsed + 1 + work) + pointRate * columns (painted τ J G))
      (linearRate*(1+xs.length+job.m+first.pass.picked) + C_slice * first.pass.tested +
        pointRate * columns (painted τ I K)) := by
  have left := d.charged now
  have normal := d.normalized
  rw [end_columns,start_columns step] at left
  have total := phasePrice_le xs.length job.m first.pass.picked
  rw [linearRate,Nat.add_mul]
  unfold TreeBill at normal left ⊢
  unfold frontTime
  omega

end Passage


end DCH.Unified.Merger.PhysMergerFinal.Finish
