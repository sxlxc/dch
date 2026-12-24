module
public import DCH.Unified.Merger.DisjointCore.Draft
public import DCH.Unified.Merger.DisjointRetarget.Drain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow GuardWindowBridge Schedule Queue DisjointRetarget.Tagged
namespace LocalSearch

structure Fence where
  l : ℕ
  r : ℕ
  a : Row
  b : Row
  diff : l ≠ r

def Fence.live (z : Fence) (h : Heap) := h.lookup z.l = some z.a ∧ h.lookup z.r = some z.b
def Fence.cut (z : Fence) (h : Heap) :=
  (h.insert z.l (Function.update z.a 4 .nil)).insert z.r (Function.update z.b 3 .nil)

structure Clipped (phy : Heap) (e : Event) where
  z : Fence
  live : z.live phy
  left : e.row 8 = .ptr z.l
  right : e.row 9 = .ptr z.r
  chains : Chains (z.cut phy) e.query

def unplug : Micro := .seqList [.read 6 8 1,.read 1 8 2,.read 1 9 3,.read 2 4 4,
  .read 3 3 5,.write 2 4 8,.write 3 3 8]
def restore : Micro := .seqList [.write 2 4 4,.write 3 3 5,.copy 8 6]
def bookmark (z : Fence) (s : Mem) (i : ℕ) :=
  (((((s.put 1 (.ptr i)).put 2 (.ptr z.l)).put 3 (.ptr z.r)).put 4 (z.a 4)).put 5 (z.b 3))

variable {z : Fence} {h g : Heap} {s : Mem} {i : ℕ} {v : Row} {e : Event}

theorem Fence.same (p : z.live h) : (z.cut h).keys = h.keys := by
  rw [Fence.cut,keys_insert_eq,keys_insert_eq,
    Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some p.1)),
    Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some p.2))]

theorem Fence.move (p : z.live h) (sub : CertRefine.Seed.Contains h g) : z.live g :=
  ⟨sub _ _ p.1,sub _ _ p.2⟩

theorem Fence.sub (z : Fence) (inc : CertRefine.Seed.Contains h g) :
    CertRefine.Seed.Contains (z.cut h) (z.cut g) := by
  intro k v lk
  by_cases r : k = z.r
  · subst k;rw [Fence.cut,Finmap.lookup_insert] at lk ⊢;exact lk
  rw [Fence.cut,Finmap.lookup_insert_of_ne _ r] at lk ⊢
  by_cases l : k = z.l
  · subst k;rw [Finmap.lookup_insert] at lk ⊢;exact lk
  rw [Finmap.lookup_insert_of_ne _ l] at lk ⊢
  exact inc _ _ lk

theorem Fence.free (z : Fence) (l : i ≠ z.l) (r : i ≠ z.r) :
    (z.cut h).lookup i = h.lookup i := by
  rw [Fence.cut,Finmap.lookup_insert_of_ne _ r,Finmap.lookup_insert_of_ne _ l]

theorem unplug_runs (lk : s.heap.lookup i = some v) (ptr : s.reg 6 = .ptr i)
    (nil : s.reg 8 = .nil) (slot : v 8 = .ptr e.slot) (rd : s.heap.lookup e.slot = some e.row)
    (l : e.row 8 = .ptr z.l) (r : e.row 9 = .ptr z.r) (p : z.live s.heap) :
    (unplug.toRoutine 8).Runs s ⟨(bookmark z s e.slot).reg,z.cut s.heap⟩ 13 s.size := by
  have ev : unplug.exec s = some ⟨(bookmark z s e.slot).reg,z.cut s.heap⟩ := by
    simp +decide [unplug,Step.exec,Step.seqList,Store.put,ptr,nil,lk,slot,rd,l,r,p.1,p.2,
      Finmap.lookup_insert_of_ne _ z.diff.symm,Fence.cut,bookmark]
  exact (Step.sound _ _ ev).1

theorem restore_runs (p : z.live h) (nil : s.reg 8 = .nil) (i : ℕ) :
    (restore.toRoutine 8).Runs ⟨(bookmark z s i).reg,z.cut h⟩
      ⟨((bookmark z s i).put 6 .nil).reg,h⟩ 5 (z.cut h).keys.card := by
  have eq : ((z.cut h).insert z.l z.a).insert z.r z.b = h := by
    apply Finmap.ext_lookup
    intro j
    by_cases e : j = z.r
    · rw [e,Finmap.lookup_insert,p.2]
    rw [Finmap.lookup_insert_of_ne _ e]
    by_cases n : j = z.l
    · rw [n,Finmap.lookup_insert,p.1]
    rw [Finmap.lookup_insert_of_ne _ n,z.free n e]
  have ev : restore.exec ⟨(bookmark z s i).reg,z.cut h⟩ =
      some ⟨((bookmark z s i).put 6 .nil).reg,h⟩ := by
    have l : (z.cut h).lookup z.l = some (Function.update z.a 4 .nil) := by
      rw [Fence.cut,Finmap.lookup_insert_of_ne _ z.diff,Finmap.lookup_insert]
    have r : (z.cut h).lookup z.r = some (Function.update z.b 3 .nil) := Finmap.lookup_insert _
    simp +decide [restore,Step.exec,Step.seqList,Store.put,bookmark,nil,l,r,
      Finmap.lookup_insert_of_ne _ z.diff.symm,eq]
  exact (Step.sound _ _ ev).1

end LocalSearch

end DCH.Unified.Merger.DisjointCoreBack
