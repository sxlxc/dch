module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeCharge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Journal
import Mathlib.Tactic

/-! Join the tree trace for the first sweep with the indexed reverse trace. -/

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

def frontTime (xs : List Point) := Start.fullRate*(1+xs.length)

def openUnits (job : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  1 + xs.length + job.m + (Start.fullRate + prepareRate)*(1 + xs.length + damage job τ)

def buildUnits (first : First a target elapsed τ) :=
  (Reverse.bands first).length + xs.length + 2

def rayUnits (first : First a target elapsed τ) := Refine.sliceUnits
  (Reverse.Indexed.columnRate * Reverse.Indexed.clipped job τ (Reverse.bands first))

private theorem prework {a c n m r d x z rem p k b t : ℕ}
    (base : x + rem ≤ z + b) (pay : p + t ≤ x + c*(n+d)) (pos : 1 ≤ r)
    (one : b ≤ r*(n+m)) :
    a*n + (p+k-k) + (t+rem) ≤ z + r*(n+m+(a+c)*(n+d)) := by
  have more := Nat.le_mul_of_pos_left ((a+c)*(n+d)) pos
  rw [Nat.mul_add r]
  rw [Nat.add_mul a,Nat.mul_add a] at more ⊢
  omega

private theorem openRate_pos (a b c d : ℕ) : 1 ≤ Journal.rate a b c d := by
  unfold Journal.rate
  omega

private theorem prepaid (first : First a target elapsed τ) (current : Current job τ) :
    frontTime xs + (preparation first.n xs + first.pass.cost - first.pass.cost) +
      (archiveReserve first.rows + untouched job) ≤
    job.x.reserve + Journal.openRate * openUnits job τ := by
  have pos : 1 ≤ Journal.openRate := openRate_pos SpineFront.C_front rate_sp
    SplitterFast.K_step (TaggedBuild.rate+C_col_free)
  rw [frontTime,openUnits]
  exact prework (a:=Start.fullRate) (c:=prepareRate) (d:=damage job τ) (r:=Journal.openRate)
    (t:=archiveReserve first.rows) (p:=preparation first.n xs) (k:=first.pass.cost)
    (n:=1+xs.length) (m:=job.m)
    (initial_reserve job) (current first.prepared.price) pos
    ((Nat.le_add_right ..).trans (Journal.open_cost xs.length job.m))

private theorem build {m n : ℕ} :
    397*m + (treeRate+17+58)*(m+n+2) + 33 ≤ Journal.buildRate*(m+n+2) := by
  simp only [Journal.buildRate,Nat.add_mul]
  omega

namespace Passage

def queue (first : First a target elapsed τ) : Phase.Queue :=
  ⟨[],first.pass.parked,first.pass.tested,first.pass.picked⟩

def other (d : Passage first s y events div initial final work) :=
  2*Wide + 1 + extras job + Forward.fullPrice xs.length first.pass.picked + 1 + (6172 + 74*first.pass.picked) + sorting first + 9 +
    Reverse.Index.stepFee*d.result.sw.ops.length +
    Reverse.Indexed.preCost (Reverse.bands first).length xs.length 0 +
    Reverse.publicationCost d.result.sw.zs.reverse d.result.sw.edit events

theorem paid (d : Passage first s y events div initial final work)
    (current : Current job τ) :
    Journal.Paid job.x.reserve (untouched job) (frontTime xs) (elapsed + 1 + (work - d.result.normalizeCost - 1))
      (openUnits job τ) (buildUnits first) (rayUnits first) d.other first.rows
      (queue first) d.result.sw.edit d.result.sw.ops := by
  let cost := preparation first.n xs + first.pass.cost
  let n := d.result.constructionCost + (d.result.sw.ops.map Prod.fst).sum + C_slice * rayUnits first
  let units := Reverse.Indexed.clipped job τ (Reverse.bands first)
  have b := (d.result.sw.setup_le (Reverse.history first).repaired
    (Reverse.history first).packet).trans build
  have paid := Journal.combine (k:=cost) (n:=n) (fuel:=rayUnits first) (cleanup:=d.other)
    (Nat.le_add_left _ _) (prepaid first current) le_rfl b first.pass.ledger d.result.sw.trace
    d.result.sw.fees ⟨_,(Nat.le_add_right ..).trans (Nat.le_add_right ..),d.result.price.construction,by
      unfold n
      omega⟩
  obtain ⟨log,trace,cap,count,bill⟩ := paid
  refine ⟨log,trace,cap,count,?_⟩
  have upper := first.price
  have total := d.price
  have firstBound := first.pass.paid
  have secondBound := d.result.price.bound
  have fee := d.result.cost
  have room : Reverse.Indexed.columnRate * units ≤ C_slice * rayUnits first :=
    (Refine.sliceUnits_bound _).1
  simp only [units,Reverse.Indexed.columnRate,Nat.add_mul] at room
  simp only [other,n,cost,queue,Reverse.Indexed.preCost,Nat.mul_zero] at bill secondBound ⊢
  rw [Nat.mul_add C_slice] at bill ⊢
  omega

end Passage


end DCH.Unified.Merger.PhysMergerFinal.Finish
