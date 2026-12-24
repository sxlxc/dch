module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Execute
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Capture
import Mathlib.Tactic

/-! Capture the old queue, settle trims, and update selected endpoints without overwriting the original flags. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Launch (seekOnly selectTime regAt tableMem argReg Width StoreAt table)
open Probe (Count pos)
variable {i : Fin 24} {y₀ : StoreAt}

open Launch (Charge Paid refreshRate workspace)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


abbrev Whole := StageWidth + R_tp + Count
abbrev Full := Store Whole 10
def stop : Fin Whole := Fin.castAdd Count (Banks.right StageWidth R_tp (port 27))
def fixAll (side : Bool) : Routine Whole 10 :=
  .seq stop (((Launch.refresh side).bank R_tp).bank Count) ((update side).bank Count)
def prepare (side : Bool) : Routine Whole 10 := .seq stop (capture side) (fixAll side)

def finish (r : Report) (regs : Register) (v : State) (tags : Roles) : Full :=
  (Banks.store (r.extend regs).reg v.reg v.heap).extend tags

def preparation (n : ℕ) (xs : List Point) := captureTime + 1 + (n+1+updateTime xs)
def maximum (t : CursorMem) (w : Work root I J K G u b flip p xs h f src out) :=
  t.size+1+24*workspace w

theorem prepare_runs (a : Enclosed w t) (s : Full)
    (before : (table s.base.base.base).base.base.base = record t w.a.pivot)
    (read : Probe.Reading w (table s.base.base.base)) :
    ∃ r regs v rows n, (prepare b).Runs s (finish r regs v (roles b w.sites))
      (preparation n xs) (maximum t w) ∧ Prepared a r regs v.heap rows n := by
  obtain ⟨d,save,eq⟩ := capture_runs a s.base before s.extra
  rw [Store.extend_base] at save
  obtain ⟨r,regs,n,prior,run,res⟩ :=
    Launch.refresh_runs a d.base.base (by rw [eq];exact before) (by rw [eq];exact read) d.base.extra
  rw [Store.extend_base] at run
  have first := (Launch.refresh b).bank_runs d.extra run
  rw [Store.extend_base] at first
  obtain ⟨v,rows,step,ok,_⟩ := update_runs res d.extra
  have body := Routine.seq_runs stop (((Launch.refresh b).bank R_tp).bank_runs (roles b w.sites) first)
    ((update b).bank_runs (roles b w.sites) step)
  exact ⟨r,regs,v,rows,n,(Routine.seq_runs stop save body).mono le_rfl
    (max_le (by unfold maximum;omega) (max_le le_rfl run.output_size)),ok⟩

def prepareRate := captureTime + 1 + (refreshRate + 1 + (2*R_tp + 1 + Fixed.sweepRate))

theorem Prepared.price (ok : Prepared a r regs g rows n) :
    Charge w (preparation n xs) prepareRate w.sites rows := by
  obtain ⟨⟨prior,_,res,done,_⟩⟩ := ok
  have update_ : Paid w (updateTime xs) (2*R_tp + 1 + Fixed.sweepRate) := by
    filter_upwards with τ
    intro x y c
    rw [updateTime,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  have last : Charge w (updateTime xs) (2*R_tp + 1 + Fixed.sweepRate) prior rows := by
    filter_upwards [update_] with τ fee
    intro x y c
    rw [done.reserve,Nat.add_comm]
    exact Nat.add_le_add_left (fee x y c) _
  have price := ((Launch.paid_const w (le_refl captureTime)).charge
    (rows:=w.sites) (next:=w.sites) rfl).add (res.paid.add last)
  exact price

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
