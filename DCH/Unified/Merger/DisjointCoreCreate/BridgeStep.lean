module
public import DCH.Unified.Merger.DisjointCoreCreate.BridgePath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Bridge
open TieBookWrapper (bit)

def step : Micro := .seq (.read 9 9 10) (.ifEq 10 13 (.clear 9)
  (.seqList [.read 9 4 11,.read 10 4 12,.ifEq 11 12 (.copy 10 9)
    (.seq (.copy 9 14) (.clear 9))]))

def seek : TieBookWrapper.Code := repeatWhileNeq 9 13 8 (step.toRoutine 8)

structure Frame (s t : Mem) : Prop where
  heap : t.heap = s.heap
  low : ∀ i : Fin 16, i.val < 9 → t.reg i = s.reg i

variable {s t u : Mem} {p q : Loc} {qs : List Loc}

theorem Frame.trans (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨b.heap.trans a.heap,fun i hi => (b.low i hi).trans (a.low i hi)⟩

theorem Frame.size (a : Frame s t) : t.size = s.size := by simp [Store.size,a.heap]

structure Start (s : Mem) (xs : List Loc) : Prop where
  path : Path s.heap xs
  cur : s.reg 9 = first xs
  nil : s.reg 13 = .nil
  prev : s.reg 14 = .nil

theorem last (a : Start s [p]) :
    ∃ t, (step.toRoutine 8).Runs s t 11 s.size ∧ Frame s t ∧ t.reg 9 = t.reg 13 ∧ t.reg 13 = .nil ∧
      t.reg 10 = .nil ∧ t.reg 14 = .nil := by
  obtain ⟨r,lk,n,_⟩ := a.path.1
  let t := (s.put 10 .nil).put 9 .nil
  have cur : s.reg 9 = .ptr p.addr := a.cur
  have ev : step.exec s = some t := by
    simp +decide [step,Step.exec,Store.put,cur,lk,n,a.nil,t,first,front,optPtr]
  refine ⟨t,(Step.sound _ _ ev).1,⟨rfl,?_⟩,?_,?_,?_,?_⟩
  · intro i hi;fin_cases i <;> first | rfl | contradiction
  all_goals simp +decide [t,Store.put,a.nil,a.prev]

theorem advance (a : Start s (p::q::qs)) :
    ∃ t, (step.toRoutine 8).Runs s t 11 s.size ∧ Frame s t ∧
      if p.side = q.side then Start t (q::qs)
      else t.reg 9 = t.reg 13 ∧ t.reg 13 = .nil ∧ t.reg 10 = .ptr q.addr ∧ t.reg 14 = .ptr p.addr := by
  obtain ⟨⟨r,lk,n,b,_⟩,tail⟩ := a.path
  obtain ⟨z,read,_,c,_⟩ := tail.1
  have cur : s.reg 9 = .ptr p.addr := a.cur
  change r 9 = .ptr q.addr at n
  let v := ((s.put 10 (.ptr q.addr)).put 11 (bit p.side)).put 12 (bit q.side)
  by_cases e : p.side = q.side
  · simp only [ite_eq_left e]
    let t := v.put 9 (.ptr q.addr)
    have ev : step.exec s = some t := by
      simp +decide [step,Step.seqList,Step.exec,Store.put,cur,lk,n,b,read,c,a.nil,t,v,e]
    refine ⟨t,(Step.sound _ _ ev).1,⟨rfl,?_⟩,tail,?_,?_,?_⟩
    · intro i hi;fin_cases i <;> first | rfl | contradiction
    all_goals simp +decide [t,v,Store.put,a.nil,a.prev,first,front,optPtr]
  · simp only [ite_eq_right e]
    let t := (v.put 14 (.ptr p.addr)).put 9 .nil
    have ne : bit p.side ≠ bit q.side := by
      cases hp : p.side <;> cases hq : q.side <;> simp [hp,hq,bit] at e ⊢
    have ev : step.exec s = some t := by
      simp +decide [step,Step.seqList,Step.exec,Store.put,cur,lk,n,b,read,c,a.nil,t,v,ne]
    refine ⟨t,(Step.sound _ _ ev).1,⟨rfl,?_⟩,?_,?_,?_,?_⟩
    · intro i hi;fin_cases i <;> first | rfl | contradiction
    all_goals simp +decide [t,v,Store.put,a.nil]

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
