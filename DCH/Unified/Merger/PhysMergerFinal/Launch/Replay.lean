module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Batch
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Prepared
import Mathlib.Tactic

/-! Reload both search results using only the saved registers. The repair may run on a later heap. -/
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

abbrev StageWidth := BankSize + R_tp
abbrev Register := Fin R_tp → Word

def table (r : Report) := tableMem r.base
def startReg (r : Report) := r.base.base.reg (argReg (editArg 1))
def atSite (r : Report) := r.base.reg (regAt 0)

structure Snapshot (w : Work root I J K G u b flip p xs h f src out) (t : CursorMem)
    (r : Report) : Prop where
  recordEq : (table r).base.base.base.reg = (record t w.a.pivot).reg
  decisions : Decisions w (table r).extra
  saved : ∀ back i, Answer w (table r).extra back i r.extra

theorem All.snapshot (good : All w t r) : Snapshot w t r :=
  ⟨congrArg Store.reg good.1.start,good.2.1,good.2.2⟩

theorem Snapshot.head (a : Enclosed w t) (good : Snapshot w t r) : startReg r = front w.addresses := by
  change (table r).base.base.base.reg (recallArg 1) = _
  rw [good.recordEq]
  change ((t.extend (oldKey w.a.pivot)).extend (oldFields w.a.pivot)).reg (recallArg 1) = _
  simp only [recallArg,Store.extend,Fin.addCases_left]
  exact a.head

theorem Snapshot.preserve (good : Snapshot w t r) (eq : d.reg = r.reg) : Snapshot w t d := by
  obtain ⟨a,b,c⟩ := good
  cases r;cases d
  dsimp only at eq
  subst_vars
  exact ⟨a,b,c⟩

def replay {α : Type} (rd : Fin BankSize → α) (nil : α) (i : Fin 24) (j : Fin R_tp) : α :=
  if j = high 0 then rd (Fin.castAdd Words (regAt 0)) else
  if j = high 16 then rd (Fin.castAdd Words (Fin.castAdd R_tp (argReg (editArg 1)))) else
  if j = high 18 then rd (Fin.castAdd Words (flagAt false i)) else
  if j = high 19 then rd (Fin.castAdd Words (flagAt true i)) else
  if j = high 6 then rd (Banks.right Width Words (index (pos false i) 0)) else
  if j = high 20 then rd (Banks.right Width Words (index (pos true i) 0)) else
  if j = high 7 then rd (Banks.right Width Words (index (pos false i) 1)) else
  if j = high 21 then rd (Banks.right Width Words (index (pos true i) 1)) else
  if j = high 8 then rd (Banks.right Width Words (index (pos false i) 2)) else
  if j = high 22 then rd (Banks.right Width Words (index (pos true i) 2)) else
  if j = high 9 then rd (Banks.right Width Words (index (pos false i) 3)) else
  if j = high 23 then rd (Banks.right Width Words (index (pos true i) 3)) else
  nil

def spec (i : Fin 24) (j : Fin R_tp) : Source BankSize :=
  match replay some none i j with
  | some k => .copy k
  | none => .clear
def restart (i : Fin 24) := FrontWire.fill (spec i)
def loaded (r : Report) (i : Fin 24) : State :=
  ⟨fun j => match replay some none i j with
            | some k => r.reg k
            | none => .nil,r.heap⟩

theorem restart_runs (r : Report) (i : Fin 24) (scratch : Register) :
    (restart i).Runs (r.extend scratch) (r.extend (loaded r i).reg) (2*R_tp) r.size := by
  apply FrontWire.fill_runs
  intro j
  unfold spec loaded
  dsimp only
  cases replay some none i j <;> rfl

theorem loaded_args (r : Report) (i : Fin 24) :
    let s := loaded r i
    bankRegs s 0 = atSite r ∧ bankRegs s 15 = .nil ∧ bankRegs s 16 = startReg r ∧
    bankRegs s 18 = (table r).extra (pos false i) ∧ bankRegs s 19 = (table r).extra (pos true i) ∧
    bankRegs s 6 = r.extra (index (pos false i) 0) ∧ bankRegs s 7 = r.extra (index (pos false i) 1) ∧
    bankRegs s 8 = r.extra (index (pos false i) 2) ∧ bankRegs s 9 = r.extra (index (pos false i) 3) ∧
    bankRegs s 20 = r.extra (index (pos true i) 0) ∧ bankRegs s 21 = r.extra (index (pos true i) 1) ∧
    bankRegs s 22 = r.extra (index (pos true i) 2) ∧ bankRegs s 23 = r.extra (index (pos true i) 3) := by
  have sep (k l : Fin 32) : slot (laneReg k) = slot (laneReg l) ↔ k.val = l.val :=
    ⟨fun eq => Classical.byContradiction fun h => Fusion.slots_ne (i:=laneReg k) (j:=laneReg l) h eq,
     fun eq => congrArg (fun u => slot (laneReg u)) (Fin.ext eq)⟩
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp (config := {maxSteps := 50000}) [loaded,bankRegs,Fusion.reg_saved,high,replay,sep]
  all_goals rfl

theorem Snapshot.prepared (good : Snapshot w t r) (entry : w.sites[i.val]? = some z)
    (mem : z ∈ stream false w.hist) (ptr : atSite r = .ptr z.addr) :
    Refresh.Prepared w z (loaded r i) := by
  obtain ⟨cur,nil,_,a,c,p,q,d,e,g,h,k,l⟩ := loaded_args r i
  have bit := good.decisions z mem i entry
  refine ⟨cur.trans ptr,nil,by rw [a];exact bit false,by rw [c];exact bit true,?_,?_⟩
  · intro zero
    obtain ⟨s,n,res,saved⟩ := good.saved false i z entry mem (a.symm.trans zero)
    exact ⟨s,n,res,p.trans (saved 0),q.trans (saved 1),d.trans (saved 2),e.trans (saved 3)⟩
  intro zero
  obtain ⟨s,n,res,saved⟩ := good.saved true i z entry mem (c.symm.trans zero)
  exact ⟨s,n,res,g.trans (saved 0),h.trans (saved 1),k.trans (saved 2),l.trans (saved 3)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
