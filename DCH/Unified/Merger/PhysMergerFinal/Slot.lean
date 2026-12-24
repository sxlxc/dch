module
public import DCH.Unified.Merger.PhysMergerFinal.SeekAt
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

namespace Probe

abbrev Width := CopyWidth + R_tp
abbrev Bank := Store Width 10
def answer : Fin Width := Banks.right CopyWidth R_tp (high 14)
def atIndex (b east : Bool) (i : Fin 24) : Machine :=
  .seq (port 27) (seekAt b i)
    (ifEq (high 0) (high 15) (.skip _ _) (classify east))

def runAt (b east : Bool) (i : Fin 24) : Routine Width 10 :=
  .seq answer loadCrossing (RegisterMap.program (atIndex b east i) (Banks.right CopyWidth R_tp))

def baseCost (k : ℕ) := seekFee + 1 + (k+1)
def slotCost (k : ℕ) := 2*R_tp + 1 + baseCost k

def Slot (w : Work root I J K G u b flip p xs h f s out)
    (east : Bool) (i : Fin 24) (value : Word) :=
  ∀ z, w.sites[i.val]? = some z → z ∈ stream false w.hist → w.Decides z east value

variable (a : Enclosed w t)
include a

theorem atIndex_runs (east : Bool) (i : Fin 24) :
    ∃ y, (atIndex b east i).Runs (crossingBank w t) y (baseCost (rate*(1+xs.length)))
      (copied t w.a.pivot).size ∧ y.heap = (copied t w.a.pivot).heap ∧
      Slot w east i (bankRegs y 14) := by
  obtain ⟨v,seek,hp,nil,off|hit⟩ := a.seekAt_runs i
  · have skip := ifEq_true (Q:=classify east) (off.1.trans nil.symm) (Routine.skip_runs v)
    have call := Routine.seq_runs (port 27) seek skip
    exact ⟨_,call.mono (Nat.add_le_add_left (Nat.add_le_add_right (Nat.zero_le _) _) _)
      (max_le le_rfl (max_le seek.output_size seek.output_size)),hp,
      fun z eq mem => (off.2 z eq mem).elim⟩
  obtain ⟨z,eq,mem,args⟩ := hit
  have ne : v.reg (high 0) ≠ v.reg (high 15) := by
    change bankRegs v 0 ≠ bankRegs v 15
    rw [args.2.1,nil];intro e;contradiction
  obtain ⟨y,run,same,bit⟩ := a.classify_runs mem east args
  have call := Routine.seq_runs (port 27) seek (ifEq_false (P:=.skip _ _) ne run)
  refine ⟨_,call.mono le_rfl (max_le le_rfl (max_le seek.output_size seek.output_size)),
    same.trans hp,?_⟩
  intro z' eq' _
  obtain rfl := Option.some.inj (eq'.symm.trans eq)
  exact bit

theorem runAt_runs (east : Bool) (i : Fin 24) (v : Bank) (state : v.base = copied t w.a.pivot) :
    ∃ y, (runAt b east i).Runs v y (slotCost (rate*(1+xs.length))) (copied t w.a.pivot).size ∧
      y.base = copied t w.a.pivot ∧ Slot w east i (y.reg answer) := by
  have fill := a.loadCrossing_runs v.extra
  rw [←state,Store.extend_base,state] at fill
  obtain ⟨q,go,hp,bit⟩ := atIndex_runs a east i
  have useBank := Banks.right_runs (a:=(copied t w.a.pivot).reg) go
  have total := Routine.seq_runs answer fill useBank
  have base : (Banks.store (copied t w.a.pivot).reg q.reg q.heap).base = copied t w.a.pivot := by
    rw [hp,Banks.store,Store.base_extend]
  refine ⟨_,total.mono le_rfl (max_le le_rfl le_rfl),base,?_⟩
  rw [answer,Banks.right_reg]
  exact bit

end Probe
end DCH.Unified.Merger.PhysMergerFinal.Start
