module
public import DCH.Unified.Merger.DisjointCoreWindow.CursorBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Cursor

open FingerTree24Mut (Step)
open WindowQueue (Rows)
variable {s t : ArchivePath.State} {h g f : Heap} {z : SiteData} {zs : List SiteData}
  {p q w a b c d : Word}

def start : Step 124 10 := .seq (.clear 0) (.seq (.copy 1 4) (batch 32))

def routine : Routine R_win 10 := (start.toRoutine 8).bank spare

theorem budget (n : ℕ) : (batch n).cost = 49*n ∧ (batch n).allocs = 0 := by
  have time : one.cost = 47 := by decide
  have space : one.allocs = 0 := by decide
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [batch,Step.cost,Step.allocs,time,space,ih.1,ih.2]
    omega

theorem start_exec (sp : Split s.heap h f) (head : s.reg 1 = front (zs.map SiteData.addr))
    (rows : Rows h zs) (nd : (zs.flatMap keys).Nodup) (small : zs.length ≤ 32) :
    ∃ t g, start.exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      Published (ranges s) g zs ∧ (∀ i ∉ zs.flatMap keys, g.lookup i = h.lookup i) ∧
      (∀ i, (i = 1 ∨ 7 ≤ i.val ∧ i ≠ 22 ∧ i ≠ 23) → t.reg i = s.reg i) ∧
      t.reg 0 = .nil ∧ t.reg 4 = .nil := by
  let u := (s.put 0 .nil).put 4 (s.reg 1)
  obtain ⟨t,g,ev,part,sz,pub,same,keep,last⟩ :=
    batch_exec (s:=u) sp rfl (show u.reg 4 = _ from head) rows nd small
  have table : ranges u = ranges s := by funext b;cases b <;> rfl
  rw [table] at pub
  refine ⟨t,g,?_,part,sz,pub,same,?_,keep 0 (by decide),last⟩
  · exact ev
  intro i hi
  rw [keep i (by omega)]
  simp [u,Store.put,show i ≠ 0 by omega,show i ≠ 4 by omega]

theorem routine_runs {v : Store R_win 10} (sp : Split v.heap h f)
    (head : v.reg (win 1) = front (zs.map SiteData.addr))
    (rows : Rows h zs) (nd : (zs.flatMap keys).Nodup) (small : zs.length ≤ 32) :
    ∃ t g, routine.Runs v t 1572 v.size ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      Published (ranges (windowBank v)) g zs ∧
      (∀ i ∉ zs.flatMap keys, g.lookup i = h.lookup i) ∧
      (∀ i, (i = 1 ∨ 7 ≤ i.val ∧ i ≠ 22 ∧ i ≠ 23) → t.reg (win i) = v.reg (win i)) ∧
      t.reg (win 0) = .nil ∧ t.reg (win 4) = .nil := by
  obtain ⟨t,g,ev,part,sz,pub,same,keep,nil,last⟩ := start_exec (s:=windowBank v) sp head rows nd small
  have run := (Step.sound _ 8 ev).1
  have cost : start.cost = 1572 := by simp [start,Step.cost,(budget 32).1]
  have allocs : start.allocs = 0 := by simp [start,Step.allocs,(budget 32).2]
  rw [cost,allocs,Nat.add_zero] at run
  have go := (start.toRoutine 8).bank_runs (v.extra (R:=124) (K:=spare)) run
  rw [show (windowBank v).extend (v.extra (R:=124) (K:=spare)) = v from Store.extend_base _] at go
  refine ⟨_,g,go,part,sz,pub,same,?_,?_,?_⟩
  · intro i hi
    simpa [win,Store.extend,windowBank,Store.base] using keep i hi
  · simpa [win,Store.extend] using nil
  simpa [win,Store.extend] using last

end Cursor

end DCH.Unified.Merger.DisjointCoreWindow
