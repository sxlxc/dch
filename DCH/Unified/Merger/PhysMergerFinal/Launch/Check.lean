module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Cost
import Mathlib.Tactic

/-! A skipped slot performs no geometric search. Only stationary headers with an inversion trigger a scan. -/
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

def chooseScan (side back : Bool) (i : Fin 24) : Routine Width 10 :=
  ifEq (regAt 0) (regAt 15) (.skip _ _)
    (ifEq (flagAt back i) (regAt 15) (scan side back i) (.skip _ _))

def check (side back : Bool) (i : Fin 24) : Routine Width 10 :=
  .seq (regAt 15) (seekOnly side i) (chooseScan side back i)

structure Base (w : Work root I J K G u b flip p xs h f src out)
    (t : CursorMem) (flags : Flags) (y : StoreAt) : Prop where
  start : (tableMem y).base.base.base = record t w.a.pivot
  kept : (tableMem y).extra = flags

def Hits (w : Work root I J K G u b flip p xs h f src out) (flags : Flags)
    (back : Bool) (i : Fin 24) (v : StoreAt) :=
  ∀ z, w.sites[i.val]? = some z → z ∈ stream false w.hist → flags (pos back i) = .nil →
    ∃ n, Scanned w z back (readout v) n

variable {i : Fin 24} {y : StoreAt} {flags : Flags}

theorem Base.size (base : Base w t flags y) : y.size = t.size :=
  congrArg (fun h : Heap => h.keys.card) (congrArg Store.heap base.start)

def Decisions (w : Work root I J K G u b flip p xs h f src out) (flags : Flags) :=
  ∀ z ∈ stream false w.hist, ∀ i : Fin 24, w.sites[i.val]? = some z →
    ∀ back, w.Decides z back (flags (pos back i))

theorem decisions {y : TableMem} (bits : Probe.Reading w y) : Decisions w y.extra :=
  fun _ mem _ eq => read_at bits mem eq

theorem check_runs (a : Enclosed w t) (base : Base w t flags y) (read : Decisions w flags)
    (back : Bool) (i : Fin 24) :
    ∃ v k, (check b back i).Runs y v k (t.size+1) ∧ Base w t flags v ∧
      Paid w k unitCost ∧ Hits w flags back i v := by
  obtain ⟨v,seek,same,nil,off|here⟩ := seekOnly_runs a i base.start
  · have skip := ifEq_true (Q:=ifEq (flagAt back i) (regAt 15) (scan b back i) (.skip _ _))
      (off.1.trans nil.symm) (Routine.skip_runs v)
    have run := Routine.seq_runs (regAt 15) seek skip
    refine ⟨v,_,run.mono le_rfl (max_le (Nat.le_succ _)
      (max_le (seek.output_size.trans (Nat.le_succ _)) (seek.output_size.trans (Nat.le_succ _)))),
      ⟨by rw [same];exact base.start,by rw [same];exact base.kept⟩,paid_const w (by unfold unitCost;omega),?_⟩
    exact fun z eq mem => (off.2 z eq mem).elim
  obtain ⟨z,eq,mem,head⟩ := here
  have ne : v.reg (regAt 0) ≠ v.reg (regAt 15) := by rw [head,nil];simp
  have here : Base w t flags v := ⟨by rw [same];exact base.start,by rw [same];exact base.kept⟩
  have flagEq : v.reg (flagAt back i) = flags (pos back i) := congrFun here.kept _
  by_cases hit : flags (pos back i) = .nil
  · have bit : ∀ d, w.Decides z d ((tableMem v).extra (pos d i)) := by
      rw [here.kept];exact read z mem i eq
    obtain ⟨q,n,go,ready,stable,_,_,_,result⟩ := scan_runs (back:=back) a mem eq here.start bit
      (by rw [here.kept];exact hit)
    have choice := ifEq_false (P:=.skip _ _) ne
      (ifEq_true (Q:=.skip _ _) ((flagEq.trans hit).trans nil.symm) go)
    have run := Routine.seq_runs (regAt 15) seek choice
    refine ⟨q,slotTime xs.length n,run.mono le_rfl (by rw [here.size];omega),
      ⟨ready,stable.trans here.kept⟩,paid_search_all mem result,?_⟩
    intro z' eq' _ _
    obtain rfl := Option.some.inj (eq'.symm.trans eq)
    exact ⟨n,result⟩
  have no : v.reg (flagAt back i) ≠ v.reg (regAt 15) := by rwa [flagEq,nil]
  have skip := ifEq_false (P:=.skip _ _) ne (ifEq_false (P:=scan b back i) no (Routine.skip_runs v))
  have run := Routine.seq_runs (regAt 15) seek skip
  exact ⟨v,_,run.mono le_rfl (by rw [here.size];omega),here,paid_const w (by unfold unitCost;omega),
    fun _ _ _ h => (hit h).elim⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
