module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Save
import Mathlib.Tactic

/-! Stage both boundaries using a single temporary pivot record. Free it and reload only pointers that refer to live records. -/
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
open FrontWire (Source Load fill fill_runs)

def scratch (x : CopyMem) (v : State) (flags : Flags) (d : Fin 3 → Word) (e : Fin 1 → Word) :=
  ((bank x v flags).extend d).extend e

def staged (t : CursorMem) (pivot : Loc) : CopyMem :=
  (record t pivot).extend (fun _ : Fin 1 => .ptr (copyAddr t))

def hold (side back : Bool) (i : Fin 24) : Routine Header 10 :=
  let j := Fin.castAdd 1 (Fin.castAdd 3 (portOf (port 27)))
  .seq j ((((copyPivot.bank R_tp).bank Count).bank 3).bank 1)
    (.seq j ((save side back i).bank 1)
      (.seq j (collectNear side back i) ((((freePivotCopy.bank R_tp).bank Count).bank 3).bank 1)))

def holdTime (n : ℕ) := 7 + 1 + (saveTime n + 1 + (nearTime n + 1 + 1))

variable {i : Fin 24} {y : TableMem}

def LocatedPair (w : Work root I J K G u b flip p xs h f src out) (z : SiteData)
    (back : Bool) (flag : Word) (v r : State) : Prop :=
  (∀ᶠ τ in levels, Located w τ z back v) ∧
    (flag = .nil → ∀ᶠ τ in levels, Located w τ z (!back) r)

theorem hold_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (at_ : w.sites[i.val]? = some z) (before : y.base.base.base = record t w.a.pivot)
    (bit : ∀ d, w.Decides z d (y.extra (pos d i))) (null : y.extra (pos back i) = .nil)
    (d : Fin 3 → Word) (e : Fin 1 → Word) :
    let far := y.extra (pos (!back) i)
    ∃ v r, (hold b back i).Runs ((y.extend d).extend e)
        (scratch (staged t w.a.pivot) v y.extra (keys r far) (headKey z)) (holdTime xs.length) (t.size+1) ∧
      LocatedPair w z back far v r := by
  intro far
  have one := copyPivot_runs t w.a.pivot (y.base.base.extra 0)
  rw [show (fun _ : Fin 1 => y.base.base.extra 0) = y.base.base.extra by funext j;fin_cases j;rfl,
    ←before,Store.extend_base] at one
  have init := (copyPivot.bank R_tp).bank_runs y.extra (copyPivot.bank_runs y.base.extra one)
  rw [Store.extend_base,Store.extend_base] at init
  have start := (((copyPivot.bank R_tp).bank Count).bank 3).bank_runs e
    (((copyPivot.bank R_tp).bank Count).bank_runs d init)
  obtain ⟨r,first,farOK⟩ := save_runs a mem at_ (bit (!back)) y.base.extra d
  obtain ⟨v,next,nearOK⟩ := near_runs a mem at_ (bit back) r.reg (keys r far) e
  rw [copied_size] at first next
  have release := (freePivotCopy.bank R_tp).bank_runs y.extra
    (freePivotCopy.bank_runs v.reg (copied_free_runs t w.a.pivot))
  have finish := (((freePivotCopy.bank R_tp).bank Count).bank 3).bank_runs (headKey z)
    (((freePivotCopy.bank R_tp).bank Count).bank_runs (keys r far) release)
  let j := Fin.castAdd 1 (Fin.castAdd 3 (portOf (port 27)))
  have call := Routine.seq_runs j start (Routine.seq_runs j ((save b back i).bank_runs e first)
    (Routine.seq_runs j next finish))
  exact ⟨v,r,call.mono le_rfl (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl))),nearOK null,farOK⟩

def mainReg (i : Fin R_tp) : Fin Header := Fin.castAdd 1 (Fin.castAdd 3 (portOf i))
def keyReg (i : Fin 3) : Fin Header := Fin.castAdd 1 (Banks.right TableWidth 3 i)
def reload : Fin R_tp → Source Header :=
  Function.update (Function.update (Function.update (Function.update
    (fun i => .copy (mainReg i)) (high 0) (.copy (Banks.right Saved 1 0)))
    (high 10) (.copy (keyReg 0))) (high 11) (.copy (keyReg 1))) (high 14) (.copy (keyReg 2))

def active (x : CopyMem) (v r : State) (z : SiteData) (far : Word) : State :=
  (((({v with heap := x.heap}).put (high 0) (.ptr z.addr)).put (high 10) (bankRegs r 6)).put
    (high 11) (bankRegs r 8)).put (high 14) far

theorem load_active (x : CopyMem) (v r : State) (z : SiteData) (far : Word) (flags : Flags) :
    Load (scratch x v flags (keys r far) (headKey z)) reload (active x v r z far).reg := by
  let l := (bank x v flags).extend (keys r far)
  let m := l.extend (headKey z)
  have start : Load m (fun i => .copy (mainReg i)) v.reg := by
    intro i
    exact ((Banks.left_reg l.reg (headKey z) x.heap _).trans
      ((Banks.left_reg _ (keys r far) _ _).trans (arg x v flags i))).symm
  have head := start.update (high 0) (x:=.copy (Banks.right Saved 1 0)) (w:=.ptr z.addr)
    (Banks.right_reg l.reg (headKey z) x.heap 0).symm
  have key (i : Fin 3) : (Source.copy (keyReg i)).Gives m (keys r far i) :=
    ((Banks.left_reg l.reg (headKey z) x.heap _).trans (Banks.right_reg ..)).symm
  exact ((head.update (high 10) (key 0)).update (high 11) (key 1)).update (high 14) (key 2)

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
