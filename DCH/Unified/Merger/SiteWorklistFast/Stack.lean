module
public import DCH.Unified.Merger.SiteWorklistFast.Site
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

variable {s : State} {f h : Rows 10} {x : Site} {xs : List Site}

theorem pop_runs (rep : FastWorklistRep f (s.reg 32) (x::xs) s.heap) :
    ∃ u a b, (pop.toRoutine 33).Runs s u 23 s.size ∧ Loaded u x.cell ∧
      u.heap = a ∪ b ∧ a.Disjoint b ∧ Owns x a ∧ FastWorklistRep f (u.reg 32) xs b ∧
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

theorem push_runs {a b : Rows 10} (load : Loaded s x.cell)
    (heap : s.heap = a ∪ b) (sep : a.Disjoint b) (one : Owns x a)
    (rest : FastWorklistRep f x.cell.nextSite xs b) :
    ∃ t, (push.toRoutine 33).Runs s t 23 (s.size+1) ∧
      FastWorklistRep f (t.reg 32) (x::xs) t.heap ∧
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
  change FastWorklistRep f (.ptr i) _ (s.heap.insert i x.cell.row)
  rw [heap]
  exact .cons one rest sep fresh

end DCH.Unified.Merger.SiteWorklistFast
