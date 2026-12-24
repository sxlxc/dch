module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Record
import Mathlib.Tactic

/-! Scan every inverted endpoint before changing any site. A fixed register bank holds up to two directed results per site. The whole pass uses a single temporary heap cell. -/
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

variable {flags : Flags} {a : Enclosed w t} {v : StoreAt}

def cellCode (b : Bool) (i : Fin Count) : Routine BankSize 10 :=
  .seq (Fin.castAdd Words (regAt 15)) ((batchCode b i).bank Words) (saveWords i)

def gather (b : Bool) : List (Fin Count) → Routine BankSize 10
  | [] => .skip _ _
  | i :: is => .seq (Fin.castAdd Words (regAt 15)) (gather b is) (cellCode b i)

def collectAll (b : Bool) := gather b (List.finRange Count)
def cellPrice := unitCost + 1 + 8
def allowanceAll (n : ℕ) := n * (1+cellPrice)

theorem cell_runs (a : Enclosed w t) (base : Base w t flags v) (read : Decisions w flags)
    (i : Fin Count) (vals : Picture) :
    ∃ r n, (cellCode b i).Runs (v.extend vals) (r.extend (patch i r vals)) n (t.size+1) ∧
      Base w t flags r ∧ Paid w n cellPrice ∧ answers w flags i (patch i r vals) := by
  have one : ∃ r k, (batchCode b i).Runs v r k (t.size+1) ∧ Base w t flags r ∧
      Paid w k unitCost ∧ answers w flags i (patch i r vals) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨r,k,run,out,cost,ok⟩ := check_runs a base read false j
      simp only [batchCode,answers,Fin.addCases_left]
      refine ⟨r,k,run,out,cost,?_⟩
      intro z hit mem null
      obtain ⟨n,res⟩ := ok z hit mem null
      exact ⟨_,n,res,(saveWords_runs r _ vals).2.1⟩
    obtain ⟨r,k,run,out,cost,ok⟩ := check_runs a base read true j
    simp only [batchCode,answers,Fin.addCases_right]
    refine ⟨r,k,run,out,cost,?_⟩
    intro z hit mem null
    obtain ⟨n,res⟩ := ok z hit mem null
    exact ⟨_,n,res,(saveWords_runs r _ vals).2.1⟩
  obtain ⟨r,k,run,out,cost,ok⟩ := one
  have first := (batchCode b i).bank_runs vals run
  have second := (saveWords_runs r i vals).1
  have call := Routine.seq_runs (Fin.castAdd Words (regAt 15)) first second
  exact ⟨r,_,call.mono le_rfl (max_le le_rfl (out.size.le.trans (Nat.le_succ _))),out,
    cost.add (paid_const w (le_refl 8)),ok⟩

theorem gather_runs (a : Enclosed w t) (base : Base w t flags v) (read : Decisions w flags)
    (is : List (Fin Count)) (regs : Picture) :
    ∃ r vals n, (gather b is).Runs (v.extend regs) (r.extend vals) n (t.size+1) ∧
      Base w t flags r ∧ Paid w n (allowanceAll is.length) ∧ ∀ i ∈ is, answers w flags i vals := by
  induction is with
  | nil =>
    have size : (v.extend regs).size ≤ t.size+1 := base.size.le.trans (Nat.le_succ _)
    exact ⟨v,regs,0,(Routine.skip_runs _).mono le_rfl size,base,paid_const w (Nat.zero_le _),by simp⟩
  | cons i is ih =>
    obtain ⟨y,prev,k,run,state,bill,rest⟩ := ih
    obtain ⟨r,n,go,out,cost,ok⟩ := cell_runs a state read i prev
    refine ⟨r,patch i r prev,_,(Routine.seq_runs _ run go).mono le_rfl
      (max_le le_rfl le_rfl),out,?_,?_⟩
    · rw [List.length_cons,allowanceAll,Nat.succ_mul,←Nat.add_assoc]
      exact bill.add cost
    intro j hj
    by_cases same : j = i
    · rwa [same]
    exact answers.preserve (rest j ((List.mem_cons.mp hj).resolve_left same)) r same

def All (w : Work root I J K G u b flip p xs h f src out) (t : CursorMem) (r : Report) :=
  Base w t (tableMem r.base).extra r.base ∧ Decisions w (tableMem r.base).extra ∧
    ∀ back i, Answer w (tableMem r.base).extra back i r.extra

theorem collectAll_runs (a : Enclosed w t) {y : Report}
    (before : (tableMem y.base).base.base.base = record t w.a.pivot)
    (read : Probe.Reading w (tableMem y.base)) :
    ∃ r n, (collectAll b).Runs y r n (t.size+1) ∧ All w t r ∧ Paid w n (allowanceAll Count) := by
  have base : Base w t (tableMem y.base).extra y.base := ⟨before,rfl⟩
  obtain ⟨r,vals,n,run,out,paid,ok⟩ := gather_runs a base (decisions read) (List.finRange Count) y.extra
  rw [Store.extend_base] at run
  rw [List.length_finRange] at paid
  refine ⟨_,n,run,?_,paid⟩
  have extra : (r.extend vals).extra = vals := by funext i;exact Banks.right_reg ..
  rw [All,extra,Store.base_extend,out.kept]
  refine ⟨out,decisions read,?_⟩
  intro back i
  have slot := ok (pos back i) (List.mem_finRange _)
  cases back <;> simp only [answers,pos,Bool.false_eq_true,↓reduceIte,Fin.addCases_left,
    Fin.addCases_right] at slot <;> exact slot

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
