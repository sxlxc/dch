module

public import DCH.Unified.Merger.SiteWorklist.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

/-- 32 is the worklist, 33 the null word and 34 the output accumulator.
The tree is placed directly in the open/closed splitter ABI. -/
def pop : Micro := .seqList [
  .read 32 0 41, .read 32 1 35, .read 32 2 36, .read 32 3 37,
  .read 32 4 38, .read 32 5 39, .read 32 6 40, .read 32 7 0,
  .read 32 8 24, .read 32 9 25, .free 32, .copy 41 32]

structure Loaded (s : State) (x : SiteRow) : Prop where
  next : s.reg 32 = x.nextSite
  left : s.reg 35 = x.leftBound
  right : s.reg 36 = x.rightBound
  head : s.reg 37 = x.outerHead
  tail : s.reg 38 = x.outerTail
  polarity : s.reg 39 = Splitter.bitWord x.polarity
  mode : s.reg 40 = Splitter.bitWord x.closed
  root : s.reg 0 = x.splitterHandle
  first : s.reg 24 = x.first
  last : s.reg 25 = x.last

variable {s : State} {f h : Rows 10} {x : Site} {xs : List Site}

theorem pop_runs (rep : WorklistRep f (s.reg 32) (x::xs) s.heap) :
    ∃ u a b, (pop.toRoutine 33).Runs s u 23 s.size ∧ Loaded u x.cell ∧
      u.heap = a ∪ b ∧ a.Disjoint b ∧ x.Owns a ∧ WorklistRep f (u.reg 32) xs b ∧
      u.reg 33 = s.reg 33 ∧ u.reg 34 = s.reg 34 ∧ s.size = u.size + 1 := by
  generalize ptr : s.reg 32 = w at rep
  generalize heap : s.heap = g at rep
  cases rep with
  | @cons i _ _ a b one rest sep fresh =>
    have del : s.heap.erase i = a ∪ b := by
      rw [heap]
      apply Finmap.ext_lookup
      intro j
      by_cases e : j = i
      · subst j; rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr fresh]
      rw [Finmap.lookup_erase_ne e, Finmap.lookup_insert_of_ne _ e]
    have lk : s.heap.lookup i = some x.cell.row := by rw [heap,Finmap.lookup_insert]
    have ex : ∃ u, pop.exec s = some u ∧ Loaded u x.cell ∧ u.heap = a ∪ b ∧
        u.reg 33 = s.reg 33 ∧ u.reg 34 = s.reg 34 := by
      simp +decide [pop,Step.seqList,Step.exec,Store.put,ptr,lk,Finmap.mem_of_lookup_eq_some lk,del]
      all_goals constructor <;> simp [SiteRow.row]
    obtain ⟨u,ev,load,eq,n,o⟩ := ex
    refine ⟨u,a,b,(Step.sound _ _ ev).1,load,eq,sep,one,load.next.symm ▸ rest,n,o,?_⟩
    rw [Store.size,Store.size,heap,eq,FingerTree24Mut.keys_insert_card_of_notMem _
      (fun m => fresh (Finmap.mem_keys.mp m))]

def push : Micro := .seqList [
  .alloc 41, .write 41 0 32, .write 41 1 35, .write 41 2 36, .write 41 3 37,
  .write 41 4 38, .write 41 5 39, .write 41 6 40, .write 41 7 0,
  .write 41 8 24, .write 41 9 25, .copy 41 32]

theorem push_runs {a b : Rows 10} (load : Loaded s x.cell)
    (heap : s.heap = a ∪ b) (sep : a.Disjoint b) (one : x.Owns a)
    (rest : WorklistRep f x.cell.nextSite xs b) :
    ∃ t, (push.toRoutine 33).Runs s t 23 (s.size+1) ∧
      WorklistRep f (t.reg 32) (x::xs) t.heap ∧
      ∀ j : Fin 48, j ≠ 32 → j ≠ 41 → t.reg j = s.reg j := by
  let i := s.heap.keys.sup Nat.succ
  let t : State := ⟨((s.put 41 (.ptr i)).put 32 (.ptr i)).reg,s.heap.insert i x.cell.row⟩
  have ev : push.exec s = some t := by
    simp +decide [push,Step.seqList,Step.exec,Store.put,t,i,load.next,load.left,load.right,
      load.head,load.tail,load.polarity,load.mode,load.root,load.first,load.last]
    congr 1
    funext j
    fin_cases j <;> simp [SiteRow.row]
  refine ⟨t,(Step.sound _ _ ev).1,?_,fun j hj hk => by simp [t,Store.put,hj,hk]⟩
  have fresh : i ∉ a ∪ b := heap ▸ FingerTree24Mut.fresh_notMem_heap s.heap
  change WorklistRep f (.ptr i) _ (s.heap.insert i x.cell.row)
  rw [heap]
  exact .cons one rest sep fresh

end DCH.Unified.Merger.SiteWorklist
