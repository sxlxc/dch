module

public import DCH.Unified.Merger.PosState.View
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

def headerRow (root : ℕ) (xs ys : List Site) : Row :=
  Function.update (directoryRow (.ptr root) (front xs) (front ys)) 9 (.scalar 0)

def mount : Step regs 10 := .seqList [
  .read 9 0 2,.read 2 0 2,.read 2 0 2,.read 2 0 10,.read 2 1 11,
  .alloc 12,.write 12 0 9,.write 12 1 10,.write 12 2 11,.const 0 8,
  .write 12 9 8,.copy 12 9,.clear 8]

def unmount : Step regs 10 := .seqList [
  .read 9 0 2,.read 9 1 10,.read 9 2 11,.free 9,.copy 2 9,.clear 8]

variable {s : State} {h f : Rows 10} {root dir : ℕ} {xs ys : List Site}

theorem mount_runs (heap : s.heap = h ∪ f) (ptr : s.reg 9 = .ptr root)
    (rt : Roots h root xs ys) :
    ∃ t dir, (mount.toRoutine 8).Runs s t 25 (s.size+1) ∧
      t.heap = (h ∪ f).insert dir (headerRow root xs ys) ∧ dir ∉ h ∧ dir ∉ f ∧
      t.reg 0 = s.reg 0 ∧ t.reg 9 = .ptr dir ∧ t.reg 10 = front xs ∧
      t.reg 11 = front ys ∧ t.reg 8 = .nil := by
  obtain ⟨k,r,⟨i,j,x,y,z,l,a,m,b,n,c⟩,rd,left,right⟩ := rt.access
  have inc : Seed.Contains h s.heap := fun _ _ e => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some e),e]
  let dir := s.heap.keys.sup Nat.succ
  let t : State := ⟨(((((((((s.put 2 (.ptr i)).put 2 (.ptr j)).put 2 (.ptr k)).put
    10 (front xs)).put 11 (front ys)).put 12 (.ptr dir)).put 8 (.scalar 0)).put
    9 (.ptr dir)).put 8 .nil).reg,s.heap.insert dir (headerRow root xs ys)⟩
  have ev : mount.exec s = some t := by
    simp +decide [mount,Step.seqList,Step.exec,Store.put,t,ptr,inc _ _ l,a,inc _ _ m,b,
      inc _ _ n,c,inc _ _ rd,left,right,dir,headerRow,directoryRow]
  have fresh : dir ∉ s.heap := fresh_notMem_heap _
  rw [heap,Finmap.mem_union,not_or] at fresh
  exact ⟨t,dir,(Step.sound _ _ ev).1,by change s.heap.insert dir _ = _;rw [heap],
    fresh.1,fresh.2,by simp +decide [t,Store.put]⟩

theorem erase_new {i : ℕ} {r : Row} (n : i ∉ h) : (h.insert i r).erase i = h := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr n]
  rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]

theorem unmount_runs (heap : s.heap = h.insert dir (headerRow root xs ys))
    (fresh : dir ∉ h) (ptr : s.reg 9 = .ptr dir) :
    ∃ t, (unmount.toRoutine 8).Runs s t 11 s.size ∧ t.heap = h ∧
      t.reg 9 = .ptr root ∧ t.reg 10 = front xs ∧ t.reg 11 = front ys ∧ t.reg 8 = .nil := by
  have lk : s.heap.lookup dir = some (headerRow root xs ys) := by rw [heap,Finmap.lookup_insert]
  have del : s.heap.erase dir = h := by rw [heap,erase_new fresh]
  let t : State := ⟨(((((s.put 2 (.ptr root)).put 10 (front xs)).put 11 (front ys)).put
    9 (.ptr root)).put 8 .nil).reg,h⟩
  have ev : unmount.exec s = some t := by
    simp +decide [unmount,Step.seqList,Step.exec,ptr,lk,Finmap.mem_of_lookup_eq_some lk,
      t,Store.put,headerRow,directoryRow,del]
  exact ⟨t,(Step.sound _ _ ev).1,rfl,by simp +decide [t,Store.put]⟩

theorem split_header {r : Row} (n : dir ∉ h) :
    (h ∪ f).insert dir r = h ∪ f.insert dir r := by
  apply Finmap.ext_lookup
  intro i
  by_cases e : i = dir
  · subst i;rw [Finmap.lookup_insert,Finmap.lookup_union_right n,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ e]
  by_cases m : i ∈ h
  · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left m]
  rw [Finmap.lookup_union_right m,Finmap.lookup_union_right m,Finmap.lookup_insert_of_ne _ e]

end DCH.Unified.Merger.PosState
