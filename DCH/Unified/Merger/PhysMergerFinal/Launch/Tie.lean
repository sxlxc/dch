module
public import DCH.Unified.Merger.PhysMergerFinal.Probe
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Input
import Mathlib.Tactic

/-! Correct a patch walk for a westward scan at a vertex. The patch walk places a tie on the left, so this case needs one additional link. -/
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

variable {s t : State} {frame : Heap} {τ : Params} {q : Exact.Query}
  {l r j : Loc} {z : Point} {wall : Bool}

def shift : Step R_tp 10 := .seqList [
  .copy (high 12) (high 13), .read (high 12) 6 (high 12),
  .read (high 12) 3 (high 12), .read (high 12) 2 (high 12)]

structure Pair (s : State) (q : Exact.Query) (back : Bool) (a b : Loc) : Prop where
  loaded : q.loaded s
  zero : bankRegs s 15 = .nil
  first : bankRegs s (if back then 13 else 12) = .ptr a.cache
  second : bankRegs s (if back then 12 else 13) = .ptr b.cache

theorem shift_runs (load : Zone.Loaded s frame q l r) (sub : Contains frame s.heap)
    (step : DirectLink frame false l j) :
    ∃ t, (shift.toRoutine (port 27)).Runs s t 7 s.size ∧ t.heap = s.heap ∧ Pair t q true l j := by
  obtain ⟨_,_,_,lk,addr,rd,nxt,read,cache⟩ := step
  have cur : s.reg (high 12) = .ptr l.cache := load.west
  let t := (((s.put (high 13) (.ptr l.cache)).put (high 12) (.ptr l.addr)).put
    (high 12) (.ptr j.addr)).put (high 12) (.ptr j.cache)
  have run : shift.exec s = some t := by
    simp only [Wing.link,Bool.false_eq_true,↓reduceIte] at nxt
    simp (disch := apply Fusion.slots_ne; decide) [shift,Step.seqList,Step.exec,t,Store.put,
      high,show s.reg (slot (laneReg 12)) = _ from cur,sub _ _ lk,addr,sub _ _ rd,nxt,sub _ _ read,cache]
  refine ⟨t,(Step.sound _ _ run).1,rfl,?_⟩
  have args := load.args
  have zero := load.zero
  constructor <;> simp (disch := apply Fusion.slots_ne; decide) [Exact.Query.loaded,t,Store.put,high,
    bankRegs,Fusion.reg_saved] at args zero ⊢
  · exact args
  exact zero

def adjust (wall : Bool) : Machine := .seq (port 27) (Zone.test true wall 12)
  (ifEq (port 14) (high 15) (.skip _ _) (shift.toRoutine (port 27)))

theorem adjust_runs (load : Zone.Loaded s frame q l r) (sub : Contains frame s.heap)
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (sign : Exact.XSign wall q τ l) (le : (l.eval τ).1 ≤ z.1)
    (prev : (l.eval τ).1 = z.1 → DirectLink frame false l j) :
    ∃ t, (adjust wall).Runs s t (Zone.cost true wall + 10) s.size ∧ t.heap = s.heap ∧
      (if (l.eval τ).1 = z.1 then Pair t q true l j else Pair t q true r l) := by
  obtain ⟨m,go,k,bit⟩ := Zone.test_runs true wall 12 load.west load.left load.args load.ready sub
  have eq : Zone.compare true wall q l = true ↔ z.1 ≤ (l.eval τ).1 := Zone.compare_iff geo sign
  have nil : m.reg (high 15) = .nil := (congrFun k.bank 15).trans load.zero
  have size : m.size = s.size := congrArg (fun g : Heap => g.keys.card) k.heap
  have at_ : Zone.Loaded m frame q l r :=
    ⟨(congrFun k.bank 12).trans load.west,(congrFun k.bank 13).trans load.east,
      nil,load.left,load.right,Exact.Query.keep load.args k.bank,load.ready⟩
  all_goals
    by_cases same : (l.eval τ).1 = z.1
    · have ne : m.reg (port 14) ≠ m.reg (high 15) := by
        rw [nil,←Fusion.reg_low,bit,eq.mpr same.ge]
        simp [Shadow.bit]
      obtain ⟨t,run,hp,out⟩ := shift_runs at_ (by rw [k.heap];exact sub) (prev same)
      have call := ifEq_false (P:=.skip _ _) ne run
      exact ⟨t,(Routine.seq_runs (port 27) go call).mono (by omega) (by simp [size]),
        hp.trans k.heap,by rw [ite_eq_left same];exact out⟩
    have no : m.reg (port 14) = m.reg (high 15) := by
      rw [nil,←Fusion.reg_low,bit]
      simp [Shadow.bit,eq,not_le.mpr (lt_of_le_of_ne le same)]
    have call := ifEq_true (Q:=shift.toRoutine (port 27)) no (Routine.skip_runs m)
    exact ⟨m,(Routine.seq_runs (port 27) go call).mono (by omega) (by simp [size]),k.heap,
      by rw [ite_eq_right same];exact ⟨at_.args,at_.zero,at_.east,at_.west⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
