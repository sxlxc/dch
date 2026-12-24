module

public import DCH.Unified.Merger.PosState.Overlay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Reverse

def step (on : Bool) : Step regs 10 := .seqList [
  .read 10 5 12,.write 12 7 (if on then 10 else 8),.read 10 1 10]

def loop (on : Bool) : Code := repeatWhileNeq 10 8 8 ((step on).toRoutine 8)

def Keep (s t : State) := t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 ∧ t.reg 11 = s.reg 11

variable {s u t : State} {xs : List Site} {on : Bool} {a : Site} {r v : Row} {g : Rows 10}

theorem Keep.trans (x : Keep s u) (y : Keep u t) : Keep s t :=
  ⟨y.1.trans x.1,y.2.1.trans x.2.1,y.2.2.trans x.2.2⟩

theorem step_runs (cur : s.reg 10 = .ptr a.addr) (nil : s.reg 8 = .nil)
    (lk : s.heap.lookup a.addr = some r) (link : r 5 = .ptr a.node)
    (node : s.heap.lookup a.node = some v) (diff : a.addr ≠ a.node) (on : Bool) :
    ∃ u, ((step on).toRoutine 8).Runs s u 5 s.size ∧ Keep s u ∧ u.reg 8 = .nil ∧
      u.reg 10 = r 1 ∧ u.heap = s.heap.insert a.node (Function.update v 7 (word on a)) := by
  let u : State := ⟨((s.put 12 (.ptr a.node)).put 10 (r 1)).reg,
    s.heap.insert a.node (Function.update v 7 (word on a))⟩
  have ev : (step on).exec s = some u := by
    cases on <;> simp +decide [step,Step.seqList,Step.exec,Store.put,u,cur,nil,lk,link,node,diff,word]
  exact ⟨u,(Step.sound _ _ ev).1,by simp +decide [Keep,u,Store.put],
    by simp +decide [u,Store.put,nil],rfl,rfl⟩

def Apart (xs : List Site) := ∀ a ∈ xs, ∀ b ∈ xs, b.addr ≠ a.node

theorem loop_runs (cur : s.reg 10 = front xs) (nil : s.reg 8 = .nil)
    (nd : (xs.map Site.node).Nodup) (sep : Apart xs) (path : Route s.heap xs)
    (write : ∀ a ∈ xs, ∃ v, s.heap.lookup a.node = some v ∧
      g.lookup a.node = some (Function.update v 7 (word on a))) :
    ∃ t, (loop on).Runs s t (7*xs.length+1) s.size ∧ Keep s t ∧ t.reg 8 = .nil ∧
      ∀ i, t.heap.lookup i = if i ∈ xs.map Site.node then g.lookup i else s.heap.lookup i := by
  induction xs generalizing s with
  | nil => exact ⟨s,whileNeq_done (cur.trans nil.symm),⟨rfl,rfl,rfl⟩,nil,by simp⟩
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨⟨r,l,n,k⟩,tl⟩ := path
    obtain ⟨v,lk,out⟩ := write a List.mem_cons_self
    have away := sep a List.mem_cons_self
    obtain ⟨u,go,keep,z,pos,heap⟩ := step_runs cur nil l k lk (away a List.mem_cons_self) on
    have path' := tl.move (g:=u.heap) (by
      intro b m w e
      rw [heap,Finmap.lookup_insert_of_ne _ (away b (.tail _ m)),e])
    obtain ⟨t,run,save,zero,reads⟩ := ih (pos.trans n) z nd.2
      (fun b m c p => sep b (.tail _ m) c (.tail _ p)) path' (by
        intro b m
        have ne : b.node ≠ a.node := fun e => nd.1 (e ▸ List.mem_map_of_mem m)
        rw [heap,Finmap.lookup_insert_of_ne _ ne]
        exact write _ (.tail _ m))
    have ne : s.reg 10 ≠ s.reg 8 := by simp [cur,front,nil]
    refine ⟨t,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by simpa using go.output_size),keep.trans save,zero,?_⟩
    intro i
    rw [reads,heap,List.map_cons]
    by_cases e : i = a.node
    · subst i; simp [nd.1,out]
    simp [e]

end Reverse

end DCH.Unified.Merger.PosState
