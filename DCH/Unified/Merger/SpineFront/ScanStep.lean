module
public import DCH.Unified.Merger.SpineFront.SplicePins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open TaggedLane Release

def firstCache (owner : Option ℕ) (vs : List Loc) :=
  optPtr ((guardRowsExcept owner vs).head?.map Loc.cache)

def firstSeen (owner : Option ℕ) (p : Word) (vs : List Loc) :=
  if p = .nil then firstCache owner vs else p

def visitGuard : Step 140 10 := .seqList [
  .read 105 7 108,.read 108 7 109,.read 108 2 110,
  .ifEq 109 133 .skip (.copy 110 106),
  .ifEq 107 104 (.ifEq 109 131 .skip (.copy 110 107)) .skip,
  .read 105 4 105]

def scanGuards := repeatWhileNeq 105 104 104 (visitGuard.toRoutine 104)

variable {s : Machine} {v lo hi : Loc} {vs : List Loc} {node loc : Row}
theorem guard_step (cur : s.reg 105 = .ptr v.node) (nil : s.reg 104 = .nil)
    (rd : s.heap.lookup v.node = some node) (ptr : node 7 = .ptr v.addr)
    (next : node 4 = after vs) (lk : s.heap.lookup v.addr = some loc)
    (tag : loc 7 = optPtr v.shortcut) (cache : loc 2 = .ptr v.cache)
    (west : s.reg 106 = .ptr lo.cache)
    {owner : Option ℕ} (left : s.reg 131 = optPtr owner)
    (right : s.reg 133 = optPtr hi.shortcut) :
    ∃ t, (visitGuard.toRoutine 104).Runs s t 18 s.size ∧ t.heap = s.heap ∧
      t.reg 105 = after vs ∧ t.reg 104 = .nil ∧ Preserved s t ∧
      t.reg 106 = .ptr (westGuard lo hi [v]).cache ∧ t.reg 107 = firstSeen owner (s.reg 107) [v] := by
  let y := ((s.put 108 (.ptr v.addr)).put 109 (optPtr v.shortcut)).put 110 (.ptr v.cache)
  let z := if v.shortcut = hi.shortcut then y else y.put 106 (.ptr v.cache)
  let w := if s.reg 107 = .nil ∧ v.shortcut ≠ owner then z.put 107 (.ptr v.cache) else z
  let t := w.put 105 (after vs)
  have eq (p q : Option ℕ) : optPtr p = optPtr q ↔ p = q := by
    cases p <;> cases q <;> simp [optPtr]
  have ev : visitGuard.exec s = some t := by
    by_cases h : v.shortcut = hi.shortcut <;> by_cases l : v.shortcut = owner <;>
      by_cases e : s.reg 107 = .nil <;>
      simp +decide [visitGuard,Step.seqList,Step.exec,cur,rd,ptr,lk,tag,next,cache,nil,left,right,
        Store.put,y,z,w,t,h,l,e,eq]
    all_goals split_ifs <;> simp +decide [cur,rd,next,left,nil,e]
  have keep (i : Fin 140) (m : i.val < 105 ∨ 110 < i.val) : t.reg i = s.reg i := by
    unfold t w z y
    split_ifs <;> simp [Store.put,show i ≠ 105 by omega,show i ≠ 106 by omega,
      show i ≠ 107 by omega,show i ≠ 108 by omega,show i ≠ 109 by omega,show i ≠ 110 by omega]
  refine ⟨t,(Step.sound _ 104 ev).1.mono (by decide) le_rfl,?_,by simp [t,Store.put],
    (keep 104 (by decide)).trans nil,fun i h => keep i (by unfold safe at h;omega),?_,?_⟩
  · unfold t w z
    split_ifs <;> rfl
  all_goals
    by_cases h : v.shortcut = hi.shortcut <;> by_cases l : v.shortcut = owner <;>
      by_cases e : s.reg 107 = .nil <;>
      simp +decide [t,w,z,y,Store.put,h,l,e,westGuard,guardRowsExcept,firstSeen,firstCache,optPtr,west]
    all_goals split_ifs <;> simp +decide [west,e]

theorem west_cons (lo hi v : Loc) (vs : List Loc) :
    westGuard (westGuard lo hi [v]) hi vs = westGuard lo hi (v::vs) := by
  by_cases e : v.shortcut = hi.shortcut <;> simp [westGuard,guardRowsExcept,e,List.getLast?_cons]

theorem first_cons (owner : Option ℕ) (p : Word) (v : Loc) (vs : List Loc) :
    firstSeen owner (firstSeen owner p [v]) vs = firstSeen owner p (v::vs) := by
  by_cases e : v.shortcut = owner <;> by_cases h : p = .nil <;>
    simp [firstSeen,firstCache,guardRowsExcept,optPtr,e,h]

end DCH.Unified.Merger.SpineFront
