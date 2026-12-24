module

public import DCH.Unified.Merger.MergerReplace.Connect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Splice

/-- Incoming link in the previous shell (or core directory), retiring
occurrence, and tagged coordinate cache. -/
structure Cut where
  parent : ℕ
  field : Fin 10
  victim : ℕ
  cache : ℕ
  before : Row
  old : Row

structure Cut.Stored (c : Cut) (h : Rows 10) : Prop where
  parent : h.lookup c.parent = some c.before
  victim : h.lookup c.victim = some c.old
  target : c.before c.field = .ptr c.victim
  data : c.old 2 = .ptr c.cache
  live : c.cache ∈ h
  distinct : c.victim ≠ c.cache
  left : c.parent ≠ c.victim
  right : c.parent ≠ c.cache

def Cut.after (c : Cut) (h : Rows 10) (xs : List Cell) :=
  ((h.erase c.cache).erase c.victim).insert c.parent
    (Function.update c.before c.field (first xs (c.old 1)))

def unlink (field : Fin 10) : Step 16 10 := .seqList [
  .read 11 1 12,.read 11 2 13,.free 13,.free 11,.clear 8,
  .ifEq 0 8 (.write 10 field 12) (.write 10 field 0)]

variable {c : Cut} {s : Mem} {h f : Rows 10} {xs : List Cell}

theorem Cut.Stored.after_keys (a : c.Stored h) (xs : List Cell) :
    (c.after h xs).keys = (h.keys.erase c.cache).erase c.victim := by
  have m : c.parent ∈ h.keys := Finmap.mem_of_lookup_eq_some a.parent
  rw [Cut.after,keys_insert_eq,Finmap.keys_erase,Finmap.keys_erase,
    Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨a.left,Finset.mem_erase.mpr ⟨a.right,m⟩⟩)]

theorem Cut.Stored.sub (a : c.Stored h) (xs : List Cell) : (c.after h xs).keys ⊆ h.keys := by
  rw [a.after_keys]
  exact (Finset.erase_subset ..).trans (Finset.erase_subset ..)

theorem unlink_runs (a : c.Stored h) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (cur : s.reg 0 = head xs) (par : s.reg 10 = .ptr c.parent) (ptr : s.reg 11 = .ptr c.victim) :
    ∃ t, ((unlink c.field).toRoutine 8).Runs s t 12 s.size ∧
      t.heap = c.after h xs ∪ f ∧ t.reg 0 = head xs ∧ t.reg 8 = .nil ∧
      t.reg 9 = s.reg 9 ∧ t.reg 12 = c.old 1 := by
  have mv : c.victim ∈ h := Finmap.mem_of_lookup_eq_some a.victim
  have mp : c.parent ∈ h := Finmap.mem_of_lookup_eq_some a.parent
  have old : s.heap.lookup c.victim = some c.old := by
    rw [heap,Finmap.lookup_union_left mv,a.victim]
  have cache : c.cache ∈ s.heap := heap ▸ Finmap.mem_union.mpr (.inl a.live)
  have victim : c.victim ∈ s.heap.erase c.cache :=
    Finmap.mem_erase.mpr ⟨a.distinct,Finmap.mem_of_lookup_eq_some old⟩
  have pre : ((s.heap.erase c.cache).erase c.victim).lookup c.parent = some c.before := by
    rw [Finmap.lookup_erase_ne a.left,Finmap.lookup_erase_ne a.right,heap,
      Finmap.lookup_union_left mp,a.parent]
  let v := Function.update c.before c.field (first xs (c.old 1))
  let t : Mem := ⟨(((s.put 12 (c.old 1)).put 13 (.ptr c.cache)).put 8 .nil).reg,
    ((s.heap.erase c.cache).erase c.victim).insert c.parent v⟩
  have ev : (unlink c.field).exec s = some t := by
    cases xs <;> simp +decide [unlink,Step.seqList,Step.exec,cur,head,first,par,ptr,
      old,a.data,cache,victim,pre,t,v,Store.put]
  refine ⟨t,(Step.sound _ _ ev).1,?_,by simp +decide [t,Store.put,cur]⟩
  change ((s.heap.erase c.cache).erase c.victim).insert c.parent v = _
  rw [heap,rows_erase_union (sep _ a.live),rows_erase_union (sep _ mv),Finmap.insert_union]
  rfl

theorem swap {g : Rows 10} (dis : g.Disjoint h) :
    g ∪ (h ∪ f) = h ∪ (g ∪ f) := by
  rw [← rows_union_assoc,rows_union_comm dis,rows_union_assoc]

end Splice

end DCH.Unified.Merger.MergerReplace
