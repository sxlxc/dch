module
public import DCH.Unified.Merger.DisjointCoreWindow.Reassigned
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open TaggedLane
open FingerTree24Mut (Step)

def pair (v : Loc) := [v.node,v.addr]

def transfer : Step 124 10 := .seqList [
  .read 3 7 5,.read 3 3 6,.write 5 7 6,.write 3 3 2,.copy 3 2,.read 3 4 3]

def commitLoop : Routine 124 10 := repeatWhileNeq 3 0 8 (transfer.toRoutine 8)

variable {h g : Heap} {v : Loc} {s : State} {node loc : Row} {owner : Word}

theorem transfer_runs (pos : s.reg 3 = .ptr v.node)
    (rd : s.heap.lookup v.node = some (Function.update node 3 owner))
    (lk : s.heap.lookup v.addr = some loc) (tag : node 7 = .ptr v.addr)
    (prev : node 3 = s.reg 2) (ne : v.node ≠ v.addr) :
    ∃ t, (transfer.toRoutine 8).Runs s t 11 s.size ∧
      t.heap = (s.heap.insert v.addr (Function.update loc 7 owner)).insert v.node node ∧
      t.heap.keys = s.heap.keys ∧ t.reg 2 = .ptr v.node ∧ t.reg 3 = node 4 ∧
      ∀ i, i = 0 ∨ i = 4 ∨ 7 ≤ i.val → t.reg i = s.reg i := by
  let g := (s.heap.insert v.addr (Function.update loc 7 owner)).insert v.node node
  let t : State := ⟨((((s.put 5 (.ptr v.addr)).put 6 owner).put 2 (.ptr v.node)).put 3 (node 4)).reg,g⟩
  have back : Function.update (Function.update node 3 owner) 3 (s.reg 2) = node := by
    rw [Function.update_idem,← prev,Function.update_eq_self]
  have ev : transfer.exec s = some t := by
    simp +decide [transfer,Step.seqList,Step.exec,Store.put,t,g,pos,rd,lk,tag,
      Finmap.lookup_insert_of_ne _ ne,back]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,rfl,rfl,?_⟩
  · simp only [t,g,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr
      (Finmap.mem_of_lookup_eq_some lk)),Finset.insert_eq_of_mem (Finmap.mem_keys.mpr
      (Finmap.mem_of_lookup_eq_some rd))]
  intro i m
  simp [t,Store.put,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega]

def Pending (h g : Heap) (owner : TaggedPoint → Word) (pre vs : List Loc) :=
  ∀ l v r, vs = l ++ v :: r → ∃ node loc,
    h.lookup v.node = some node ∧ node 3 = before (pre ++ l) ∧ node 4 = after r ∧
    node 7 = .ptr v.addr ∧ h.lookup v.addr = some loc ∧
    g.lookup v.node = some (Function.update node 3 (owner v.point)) ∧ g.lookup v.addr = some loc

structure Committed (h g : Heap) (owner : TaggedPoint → Word) (vs : List Loc) : Prop where
  keys : g.keys = h.keys
  nodes : ∀ v ∈ vs, g.lookup v.node = h.lookup v.node
  locs : ∀ v ∈ vs, ∃ row, h.lookup v.addr = some row ∧
    g.lookup v.addr = some (Function.update row 7 (owner v.point))
  away : ∀ i ∉ vs.map Loc.addr, g.lookup i = h.lookup i

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
