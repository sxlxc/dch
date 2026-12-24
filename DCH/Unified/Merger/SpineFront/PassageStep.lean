module
public import DCH.Unified.Merger.SpineFront.PassageRows
public import DCH.Unified.Merger.SpineFront.ScanBank
import Mathlib.Tactic

/-! Record each transition by comparing explicit shortcut identifiers in the new packet. -/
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

def saved (i : Fin 140) := i.val < 104 ∨ i = 106 ∨ i = 107 ∨ 114 < i.val

def Same (s t : Machine) := ∀ i, saved i → t.reg i = s.reg i

structure At (s : Machine) (p u : Loc) (a b : Option Loc) : Prop where
  nil : s.reg 104 = .nil
  core : s.reg 132 = optPtr p.shortcut
  tag : s.reg 113 = optPtr u.shortcut
  cache : s.reg 114 = .ptr u.cache
  west : s.reg 111 = value a
  east : s.reg 112 = value b

def cross : Step 140 10 := .seqList [
  .ifEq 113 132 (.ifEq 109 132 .skip (.copy 110 112)) (.ifEq 109 132 (.copy 114 111) .skip),
  .copy 109 113, .copy 110 114]

theorem cross_exec (ok : At s p u a b)
    (tag : s.reg 109 = optPtr v.shortcut) (cache : s.reg 110 = .ptr v.cache) :
    ∃ t, cross.exec s = some t ∧ t.heap = s.heap ∧ Same s t ∧ t.reg 105 = s.reg 105 ∧
      At t p v (edge p false u v a) (edge p true u v b) := by
  let y := if u.shortcut = p.shortcut then
      if v.shortcut = p.shortcut then s else s.put 112 (.ptr v.cache)
    else if v.shortcut = p.shortcut then s.put 111 (.ptr u.cache) else s
  let t := (y.put 113 (optPtr v.shortcut)).put 114 (.ptr v.cache)
  have inj (x y) : optPtr x = optPtr y ↔ x = y := by cases x <;> cases y <;> simp [optPtr]
  have run : cross.exec s = some t := by
    by_cases l : u.shortcut = p.shortcut <;> by_cases r : v.shortcut = p.shortcut <;>
      simp +decide [cross,Step.seqList,Step.exec,ok.tag,ok.core,ok.cache,tag,cache,inj,l,r,t,y,Store.put]
  have keep {i : Fin 140} (a : i ≠ 111) (b : i ≠ 112) (c : i ≠ 113) (d : i ≠ 114) :
      t.reg i = s.reg i := by
    unfold t y
    split_ifs <;> simp [Store.put,a,b,c,d]
  refine ⟨t,run,?_,fun i m => keep (by unfold saved at m;omega) (by unfold saved at m;omega)
    (by unfold saved at m;omega) (by unfold saved at m;omega),
    keep (by decide) (by decide) (by decide) (by decide),?_,?_,?_,?_,?_,?_⟩
  · unfold t y;split_ifs <;> rfl
  · exact (keep (by decide) (by decide) (by decide) (by decide)).trans ok.nil
  · exact (keep (by decide) (by decide) (by decide) (by decide)).trans ok.core
  · simp [t,Store.put]
  · rfl
  · by_cases l : u.shortcut = p.shortcut <;> by_cases r : v.shortcut = p.shortcut <;>
      simp +decide [edge,Turn,t,y,Store.put,ok.west,l,r,value,optPtr]
  by_cases l : u.shortcut = p.shortcut <;> by_cases r : v.shortcut = p.shortcut <;>
    simp +decide [edge,Turn,t,y,Store.put,ok.east,l,r,value,optPtr]


end Passage
end DCH.Unified.Merger.SpineFront
