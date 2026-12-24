module
public import DCH.Unified.Merger.SpineFront.PassageStep
import Mathlib.Tactic

/-! Consume the relocation packet in its physical linked order. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage
open FingerTree24Mut (Step)
open TaggedLane Release


variable {s : Machine} {u v p lo hi : Loc} {vs pre xs : List Loc} {k f : Heap}
  {a b : Option Loc} {node loc : Row}

def load : Step 140 10 := .seqList [.read 105 7 108,.read 108 7 109,.read 108 2 110,.read 105 4 105]

def visit : Step 140 10 := .seq load cross

def scan := repeatWhileNeq 105 104 104 (visit.toRoutine 104)

theorem visit_exec (cur : s.reg 105 = .ptr v.node) (ok : At s p u a b)
    (rd : s.heap.lookup v.node = some node) (ptr : node 7 = .ptr v.addr)
    (next : node 4 = after vs) (lk : s.heap.lookup v.addr = some loc)
    (tag : loc 7 = optPtr v.shortcut) (cache : loc 2 = .ptr v.cache) :
    ∃ t, (visit.toRoutine 104).Runs s t 32 s.size ∧ t.heap = s.heap ∧ Same s t ∧
      t.reg 105 = after vs ∧ At t p v (edge p false u v a) (edge p true u v b) := by
  let y := (((s.put 108 (.ptr v.addr)).put 109 (optPtr v.shortcut)).put 110 (.ptr v.cache)).put 105 (after vs)
  have call : load.exec s = some y := by
    simp +decide [load,Step.seqList,Step.exec,cur,rd,ptr,next,lk,tag,cache,y,Store.put]
  have eq (i : Fin 140) (f : i ≠ 105) (g : i ≠ 108) (h : i ≠ 109) (l : i ≠ 110) :
      y.reg i = s.reg i := by simp [y,Store.put,f,g,h,l]
  have prep : At y p u a b := ⟨ok.nil,ok.core,ok.tag,ok.cache,ok.west,ok.east⟩
  obtain ⟨t,run,hp,keep,head,dest⟩ := cross_exec (v:=v) prep rfl rfl
  have all : visit.exec s = some t := by rw [visit,Step.exec,call,Option.bind_some,run]
  refine ⟨t,(Step.sound _ 104 all).1.mono (by decide) le_rfl,hp,?_,head,dest⟩
  intro i free
  refine (keep i free).trans (eq i ?_ ?_ ?_ ?_) <;> unfold saved at free <;> omega


def closeScan : Step 140 10 := .seq (.seq (.copy 133 109) (.read 127 2 110)) cross

theorem closed (ok : At s p u a b) (rp : s.reg 127 = .ptr hi.addr)
    (read : s.heap.lookup hi.addr = some loc) (rc : loc 2 = .ptr hi.cache)
    (r : s.reg 133 = optPtr hi.shortcut) :
    ∃ t, (closeScan.toRoutine 104).Runs s t 26 s.size ∧ t.heap = s.heap ∧ Same s t ∧
      t.reg 111 = value (edge p false u hi a) ∧ t.reg 112 = value (edge p true u hi b) := by
  let y := (s.put 109 (optPtr hi.shortcut)).put 110 (.ptr hi.cache)
  have call : (Step.seq (.copy 133 109) (.read 127 2 110)).exec s = some y := by
    simp +decide [Step.exec,r,rp,read,rc,y,Store.put]
  have prep : At y p u a b := ⟨ok.nil,ok.core,ok.tag,ok.cache,ok.west,ok.east⟩
  obtain ⟨t,run,hp,keep,_,dest⟩ := cross_exec (v:=hi) prep rfl rfl
  have all : closeScan.exec s = some t := by rw [closeScan,Step.exec,call,Option.bind_some,run]
  refine ⟨t,(Step.sound _ 104 all).1.mono (by decide) le_rfl,hp,?_,dest.west,dest.east⟩
  intro i free
  apply (keep i free).trans
  unfold saved at free
  simp [y,Store.put,show i ≠ 109 by omega,show i ≠ 110 by omega]


end Passage
end DCH.Unified.Merger.SpineFront
