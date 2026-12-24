module
public import DCH.Unified.Merger.SpineCore.Routes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open TieBookWrapper (Mem Micro)
open FingerTree24Mut (Step)
namespace Clear

variable {s : Mem} {p : Phase} {e : Entry} {g h f : Heap} {todo : List Patch} {w : Word}

def aux (s : Mem) : Phase → Row → Word
  | .lane, r => r 2
  | .site, r => r 5
  | .cut, _ => s.reg 2

private theorem execute {r row : Row}
    (cur : s.reg 0 = .ptr e.1) (nil : s.reg 8 = .nil) (rd : s.heap.lookup e.1 = some r)
    (acc : p.access e r) (target : s.heap.lookup (p.patch e).addr = some row) :
    ∃ t, (tick p).exec s = some t ∧ t.reg 0 = r p.link ∧ Kept s t ∧
      t.heap = s.heap.insert (p.patch e).addr ((p.patch e).reset row) := by
  let next := r p.link
  let reg := (((s.put 1 next).put 2 (aux s p r)).put 0 next).reg
  refine ⟨⟨reg,s.heap.insert (p.patch e).addr ((p.patch e).reset row)⟩,?_,rfl,?_,rfl⟩
  · rcases e with ⟨i,k⟩
    cases p with
    | lane =>
      change r 2 = .ptr (k.getD i) at acc
      simp only [Phase.patch] at target
      simp +decide [tick,action,Step.exec,Store.put,cur,rd,acc,target,nil,reg,aux,next,
        Phase.patch,Patch.reset,Function.update_idem]
    | site =>
      cases k <;> simp only [Phase.patch,Phase.access,optPtr] at acc target
      · obtain rfl := Option.some.inj (rd.symm.trans target)
        simp +decide [tick,action,Step.exec,Store.put,cur,rd,acc,nil,reg,aux,next,
          Phase.patch,Patch.reset,Finmap.insert_insert]
      simp +decide [tick,action,Step.exec,Store.put,cur,rd,acc,target,nil,reg,aux,next,
        Phase.patch,Patch.reset,Finmap.insert_insert]
    | cut =>
      obtain rfl := Option.some.inj (rd.symm.trans target)
      simp +decide [tick,action,Step.exec,Store.put,cur,rd,nil,reg,aux,next,
        Phase.patch,Patch.reset,Finmap.insert_insert]
      funext j
      simp [Function.update_apply]
      split_ifs <;> subst_vars <;> first | rfl | omega
  intro i hi
  have ne (j : Fin 16) (h : j.val < 8) : i ≠ j := by omega
  simp only [reg,Store.put,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide))]

theorem tick_runs (a : Mask g h (p.patch e :: todo)) (ok : Ready g p e w)
    (sp : Split s.heap h f) (cur : s.reg 0 = .ptr e.1) (nil : s.reg 8 = .nil) :
    ∃ t k, ((tick p).toRoutine 8).Runs s t 14 s.size ∧ Split t.heap k f ∧
      Mask g k todo ∧ t.reg 0 = w ∧ Kept s t := by
  obtain ⟨old,lk,nxt,access⟩ := ok.read
  obtain ⟨r,rd,same⟩ := a.read lk
  have acc : p.access e r := by
    rcases e with ⟨i,k⟩
    cases p
    · exact (same 2 (by decide)).trans access
    · exact (same 5 (by decide)).trans access
    exact access
  obtain ⟨row,target,rest⟩ := a.pop ok.vacant
  obtain ⟨t,ev,go,kept,eq⟩ := execute cur nil (sp.read rd) acc (sp.read target)
  refine ⟨t,_,(Step.sound _ _ ev).1.mono (by cases p <;> decide) (by cases p <;> exact le_rfl),
    ?_,rest,go.trans ((same _ (by cases p <;> decide)).trans nxt),kept⟩
  rw [eq]
  exact sp.insert (sp.sep _ (Finmap.mem_of_lookup_eq_some target)) _

end Clear

end DCH.Unified.Merger.SpineCore
