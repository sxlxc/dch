module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Replay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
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

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}

def helper (j : Fin 32) : Fin StageWidth := Banks.right BankSize R_tp (high j)
def prepare (b : Bool) (i : Fin 24) : Routine StageWidth 10 :=
  .seq (helper 15) (((seekOnly b i).bank Words).bank R_tp) (restart i)
def prepareTime := selectTime + 1 + 2*R_tp

theorem prepare_runs (a : Enclosed w t) (good : Snapshot w t r)
    (links : Worklist r.heap rows) (head : front (rows.map SiteData.addr) = front w.addresses)
    (i : Fin 24) (scratch : Register) :
    ∃ d, (prepare b i).Runs (r.extend scratch) (d.extend (loaded d i).reg) prepareTime r.size ∧
      Snapshot w t d ∧ d.heap = r.heap ∧ (table d).reg = (table r).reg ∧ d.extra = r.extra ∧
      bankRegs (loaded d i) 16 = front (rows.map SiteData.addr) ∧
      bankRegs (loaded d i) 15 = .nil ∧ atSite d = Seek.target b rows[i.val]? := by
  have key := (good.head a).trans head.symm
  obtain ⟨v,go,keep,_,res⟩ := seekQueue_runs (y:=r.base) b i links key
  let d := v.extend r.extra
  have eq : table d = table r := by rw [table,show d = v.extend r.extra from rfl,Store.base_extend];exact keep
  have same : d.heap = r.heap := by change (table d).heap = (table r).heap;rw [eq]
  have size : d.size = r.size := congrArg (fun g : Heap => g.keys.card) same
  have extra : d.extra = r.extra := funext fun _ => Banks.right_reg ..
  have book : Snapshot w t d := by
    constructor
    · rw [eq];exact good.recordEq
    · rw [eq];exact good.decisions
    rw [eq,extra];exact good.saved
  have run := (seekOnly b i).bank_runs r.extra go
  rw [Store.extend_base] at run
  have first := ((seekOnly b i).bank Words).bank_runs scratch run
  have last := restart_runs d i scratch
  have call := Routine.seq_runs (helper 15) first last
  refine ⟨d,call.mono le_rfl (max_le le_rfl size.le),book,same,congrArg Store.reg eq,extra,
    (loaded_args d i).2.2.1.trans ((book.head a).trans head.symm),(loaded_args d i).2.1,?_⟩
  rw [atSite,show d = v.extend r.extra from rfl,Store.base_extend]; exact res

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
