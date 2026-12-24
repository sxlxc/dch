module

public import DCH.Unified.Merger.DirectLinks.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Undo

def pop : Step regs 10 := .seqList [
  .read 10 2 12, .read 12 3 13, .read 12 4 14,
  .write 12 3 8, .write 12 4 8, .write 10 3 8, .write 10 4 8,
  .write 10 5 13, .write 10 6 14, .write 10 7 8, .write 10 8 8, .write 10 9 8,
  .read 10 1 10]

def loop := repeatWhileNeq 10 8 8 (pop.toRoutine 8)

variable {s : State} {raw h : Rows 10} {a : Site} {xs : List Site}

theorem step_runs (cur : s.reg 10 = .ptr a.addr) (nil : s.reg 8 = .nil)
    (diff : a.addr ≠ a.cache) (recov : Recover raw s.heap a) :
    ∃ t, (pop.toRoutine 8).Runs s t 25 s.size ∧
      t.reg 10 = fieldAt raw a.addr 1 ∧ t.reg 8 = .nil ∧ t.reg 9 = s.reg 9 ∧
      t.reg 11 = s.reg 11 ∧ ∀ i, t.heap.lookup i =
        if i = a.addr ∨ i = a.cache then raw.lookup i else s.heap.lookup i := by
  obtain ⟨r,v,lk,rd,cache,x,y⟩ := recov
  let t : State := ⟨((((s.put 12 (.ptr a.cache)).put 13 (v 3)).put 14 (v 4)).put 10 (r 1)).reg,
    (s.heap.insert a.cache (resetCache v)).insert a.addr (resetRow r v)⟩
  have ev : pop.exec s = some t := by
    simp +decide [pop,Step.seqList,Step.exec,cur,nil,lk,cache,rd,diff,t,
      resetCache,resetRow,Store.put]
  refine ⟨t,(Step.sound _ _ ev).1,?_,?_,?_,?_,?_⟩
  · rw [at_read x]; rfl
  · simp +decide [t,Store.put,nil]
  · simp +decide [t,Store.put]
  · simp +decide [t,Store.put]
  intro i
  by_cases e : i = a.addr
  · subst i; simp [t,x]
  by_cases k : i = a.cache
  · subst i; simp [t,y,e]
  simp [t,e,k]

theorem loop_runs (cur : s.reg 10 = front xs) (nil : s.reg 8 = .nil)
    (nd : (addresses xs).Nodup) (path : Path raw xs)
    (back : ∀ a ∈ xs, Recover raw s.heap a) :
    ∃ t, loop.Runs s t (27*xs.length+1) s.size ∧
      t.reg 8 = .nil ∧ t.reg 9 = s.reg 9 ∧ t.reg 11 = s.reg 11 ∧
      ∀ i, t.heap.lookup i = if i ∈ addresses xs then raw.lookup i else s.heap.lookup i := by
  induction xs generalizing s with
  | nil =>
    exact ⟨s,whileNeq_done (cur.trans nil.symm),nil,rfl,rfl,by simp [addresses]⟩
  | cons a xs ih =>
    change (a.addr :: a.cache :: addresses xs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨next,tail⟩ := path
    obtain ⟨u,go,pos,z,top,other,keep⟩ := step_runs cur nil nd.1.1 (back a List.mem_cons_self)
    have more (i) (m : i ∈ addresses xs) : u.heap.lookup i = s.heap.lookup i := by
      rw [keep,ite_eq_right (by rintro (rfl|rfl);exact nd.1.2 m;exact nd.2.1 m)]
    have recov : ∀ b ∈ xs, Recover raw u.heap b := by
      intro b m
      obtain ⟨r,v,l,k,w⟩ := back b (.tail _ m)
      exact ⟨r,v,(more _ (List.mem_flatMap.mpr ⟨b,m,by simp⟩)).trans l,
        (more _ (List.mem_flatMap.mpr ⟨b,m,by simp⟩)).trans k,w⟩
    obtain ⟨t,run,zero,root,save,frame⟩ := ih (pos.trans next) z nd.2.2 tail recov
    have ne : s.reg 10 ≠ s.reg 8 := by simp [cur,nil,front]
    refine ⟨t,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by simpa using go.output_size),zero,root.trans top,save.trans other,?_⟩
    intro i
    rw [frame,keep]
    change _ = if i ∈ a.addr :: a.cache :: addresses xs then _ else _
    simp only [List.mem_cons]
    split_ifs <;> first | rfl | tauto

theorem Recover.frame {f : Rows 10} (r : Recover raw h a) : Recover (raw ∪ f) (h ∪ f) a := by
  obtain ⟨v,w,lv,lw,p,x,y⟩ := r
  exact ⟨v,w,(Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lv)).trans lv,
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lw)).trans lw,p,
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some x)).trans x,
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some y)).trans y⟩

end Undo

end DCH.Unified.Merger.DirectLinks
