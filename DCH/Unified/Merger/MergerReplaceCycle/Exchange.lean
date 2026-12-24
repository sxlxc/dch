module

public import DCH.Unified.Merger.MergerReplaceCycle.Twin
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Shared
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace Splice CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {a b : Cut} {h f : Rows 10}

def exchange (i j : Fin 10) : Step 16 10 := .seqList [
  .read 11 1 2,.read 11 2 3,.read 13 1 4,.read 13 2 5,.read 13 6 6,
  .write 11 1 4,.write 11 2 5,.write 11 6 6,
  .write 13 1 2,.write 13 2 3,.write 12 j 11,.write 10 i 13,.copy 13 0]

structure Ports (s : Mem) (a b : Cut) : Prop where
  left : s.reg 10 = .ptr a.parent
  x : s.reg 11 = .ptr a.victim
  right : s.reg 12 = .ptr b.parent
  y : s.reg 13 = .ptr b.victim

theorem exchange_runs {s : Mem} (z : Twin a b h) (heap : s.heap = h ∪ f)
    (ports : Ports s a b) :
    ∃ t, ((exchange a.field b.field).toRoutine 8).Runs s t 25 s.size ∧
      t.heap = crossed a b h ∪ f ∧ t.reg 0 = .ptr b.victim ∧ t.reg 1 = s.reg 1 ∧
      t.reg 9 = s.reg 9 ∧ t.reg 10 = .ptr a.parent := by
  have inc : Seed.Contains h s.heap := by
    intro i r lk
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  let w := ((((s.put 2 (a.old 1)).put 3 (a.old 2)).put 4 (b.old 1)).put 5 (b.old 2)).put 6 (b.old 6)
  let t : Mem := ⟨(w.put 0 (.ptr b.victim)).reg,crossed a b s.heap⟩
  have parent :
      (((s.heap.insert a.victim (survivor a b)).insert b.victim (retiring a b)).insert
        b.parent (otherParent a b)).lookup a.parent = some (editedParent a b) := by
    by_cases e : a.parent = b.parent
    · rw [editedParent,ite_eq_left e,e,Finmap.lookup_insert]
    rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _ z.left,
      Finmap.lookup_insert_of_ne _ z.edited.left,editedParent,ite_eq_right e,inc _ _ z.edited.parent]
  have ev : (exchange a.field b.field).exec s = some t := by
    unfold survivor retiring otherParent at parent
    simp +decide [exchange,Step.seqList,Step.exec,Store.put,ports.x,ports.y,ports.left,ports.right,
      inc _ _ z.edited.victim,inc _ _ z.other.victim,inc _ _ z.other.parent,
      z.distinct.symm,z.right,z.other.left,parent,t,w,crossed,survivor,retiring,otherParent]
  refine ⟨t,(Step.sound _ _ ev).1,?_,by simp +decide [t,w,Store.put,ports.left]⟩
  change crossed a b s.heap = _
  simp only [heap,crossed,Finmap.insert_union]

end DCH.Unified.Merger.MergerReplaceCycle.Shared
