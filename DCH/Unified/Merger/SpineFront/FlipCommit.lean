module
public import DCH.Unified.Merger.SpineFront.FlipCells
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath CutList
open FingerTree24Mut (Step)
def demotedCache (q : Row) := Function.update (Function.update q 2 (.scalar 2)) 4 (.scalar 1)
def flipHeap (g : Heap) (a : Anchors) (l c n : Row) (owner : Word) :=
  ((g.insert a.pivot.cache (demotedCache c)).insert a.pivot.node (lowerNode n)).insert
    a.pivot.addr (Function.update l 7 owner)

variable {a : Anchors} {g f : Heap} {l c q : Row} {s y : Store R_win 10} {owner : Word}

theorem FlipCells.keys (rd : FlipCells a g l c q) :
    (flipHeap g a l c q owner).keys = g.keys := by
  have one := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.locator)
  have two := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.cacheRead)
  have three := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.nodeRead)
  simp only [flipHeap,keys_insert_eq,Finset.insert_eq_of_mem two,Finset.insert_eq_of_mem three,
    Finset.insert_eq_of_mem one]

theorem flipCommit (rd : FlipCells a g l c q) (sp : Split s.heap g f)
    (hp : y.heap = s.heap.insert a.pivot.node (Function.update (isolatedRow q) 3 owner))
    (node : y.reg (win 16) = .ptr a.pivot.node)
    (prev : y.reg (win 0) = q 3) (next : y.reg (win 1) = q 4) :
    ∃ t, ((commitPivot.toRoutine 8).bank spare).Runs y t 27 y.size ∧
      Split t.heap (flipHeap g a l c q owner) f ∧
      ∀ i : Fin spare, t.reg (Fin.natAdd 124 i) = y.reg (Fin.natAdd 124 i) := by
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  let m := windowBank y
  let z := ((((m.put 4 owner).put 0 (.ptr a.pivot.addr)).put 1 (.ptr a.pivot.cache)).put
    20 (l 8)).put 21 (l 9)
  let u := (((z.put 22 (l 3)).put 23 (l 1)).put 2 (.scalar 2)).put 3 (.scalar 1)
  let v : State := ⟨u.reg,flipHeap s.heap a l c q owner⟩
  have back : Function.update (Function.update (isolatedRow q) 3
      (q 3)) 4 (q 4) = lowerNode q := by
    funext i;fin_cases i <;> rfl
  have ptr : m.reg 16 = .ptr a.pivot.node := node
  have left : m.reg 0 = q 3 := prev
  have r : m.reg 1 = q 4 := next
  have ev : commitPivot.exec m = some v := by
    have heap : m.heap = _ := hp
    simp +decide [commitPivot,Step.seqList,Step.exec,v,u,z,Store.put,ptr,heap,left,r,
      Finmap.insert_insert,back,flipHeap,demotedCache,Finmap.lookup_insert_of_ne _ nl,
      Finmap.lookup_insert_of_ne _ nc,Finmap.lookup_insert_of_ne _ cl,sp.read rd.locator,
      rd.link,sp.read rd.cacheRead,show lowerNode q 7 = _ from rd.back]
    rw [Finmap.insert_insert_of_ne _ nc]
  have run := (commitPivot.toRoutine 8).bank_runs (y.extra (R:=124) (K:=spare))
    (Step.sound _ _ ev).1
  rw [show m.extend (y.extra (R:=124) (K:=spare)) = y from Store.extend_base _] at run
  have off {i} {row : Row} (read : g.lookup i = some row) := sp.sep i (Finmap.mem_of_lookup_eq_some read)
  exact ⟨_,run,((sp.insert (off rd.cacheRead) _).insert (off rd.nodeRead) _).insert (off rd.locator) _,fun i => by
    simp [Store.extend,Store.extra]⟩

end DCH.Unified.Merger.SpineFront
