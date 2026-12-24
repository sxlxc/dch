module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Search
import Mathlib.Tactic

/-! Execute the search after the public edit prefix. All temporary allocations have been released when the directed scan starts. -/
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
open FrontWire (fill fill_runs)

abbrev Width := Header + R_tp
abbrev StoreAt := Store Width 10

def scan (side back : Bool) (i : Fin 24) : Routine Width 10 :=
  let j := Banks.right Header R_tp (port 27)
  .seq j ((hold side back i).bank R_tp) (.seq j (fill reload)
    (RegisterMap.program (Inward.scan (!back)) (Banks.right Header R_tp)))

def allowance (k : ℕ) := 7+1 + ((fetchTime+1+(k+1+1+6)) + 1 +
    ((fetchTime+1+(2+1+(k+1))) + 1 + 1)) + 1 + (2*R_tp+1)
abbrev overhead := allowance rate

private theorem linear_bill (k n : ℕ) : allowance (k*(1+n)) ≤ allowance k * (1+n) := by
  unfold allowance
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

def readout (y : StoreAt) : State := ⟨y.extra,y.heap⟩
def tableMem (y : StoreAt) : TableMem := y.base.base.base

theorem scan_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    {i : Fin 24} (at_ : w.sites[i.val]? = some z) {y : StoreAt}
    (before : (tableMem y).base.base.base = record t w.a.pivot)
    (bit : ∀ d, w.Decides z d ((tableMem y).extra (pos d i)))
    (null : (tableMem y).extra (pos back i) = .nil) :
    ∃ q n, (scan b back i).Runs y q (overhead * (1+xs.length) + n) (t.size+1) ∧
      (tableMem q).base.base.base = record t w.a.pivot ∧ (tableMem q).extra = (tableMem y).extra ∧
      q.heap = t.heap ∧ bankRegs (readout q) 0 = .ptr z.addr ∧ bankRegs (readout q) 15 = .nil ∧
      Scanned w z back (readout q) n := by
  let far := (tableMem y).extra (pos (!back) i)
  obtain ⟨v,r,first,ok⟩ := hold_runs a mem at_ before bit null y.base.base.extra y.base.extra
  have one := (hold b back i).bank_runs y.extra first
  simp only [tableMem,Store.extend_base] at one
  let x := staged t w.a.pivot
  let pre := scratch x v (tableMem y).extra (keys r far) (headKey z)
  let start := active x v r z far
  have two : (fill reload).Runs (pre.extend y.extra) (pre.extend start.reg) (2*R_tp) t.size :=
    FrontWire.fill_runs (load_active x v r z far (tableMem y).extra) y.extra
  have lost := bit back
  rw [null] at lost
  obtain ⟨s,n,go,hp,ptr,nil,outcome⟩ := search_runs a mem lost (bit (!back)) ok
  have three := Banks.right_runs (a:=pre.reg) go
  let j := Banks.right Header R_tp (port 27)
  have last := Routine.seq_runs j two three
  have call := Routine.seq_runs j one last
  let q : StoreAt := Banks.store pre.reg s.reg s.heap
  have eq : q = pre.extend s.reg := by
    change Banks.store pre.reg s.reg s.heap = _
    rw [hp];rfl
  have read : readout q = s := by
    apply congrArg (fun reg => (⟨reg,s.heap⟩ : State)) (show q.extra = s.reg from ?_)
    funext i;exact Banks.right_reg ..
  refine ⟨q,n,call.mono ?_ (max_le le_rfl (max_le (Nat.le_succ _) (Nat.le_succ _))),?_,?_,hp,?_,?_,?_⟩
  · have le := Nat.add_le_add_right (linear_bill rate xs.length) n
    rw [←Nat.add_assoc]
    exact le
  · simp only [eq,tableMem,pre,scratch,bank,x,staged,Store.base_extend]
  · simp only [eq,tableMem,pre,scratch,bank,Store.base_extend]
    funext i;exact Banks.right_reg ..
  · rwa [read]
  · rwa [read]
  rwa [read]

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
