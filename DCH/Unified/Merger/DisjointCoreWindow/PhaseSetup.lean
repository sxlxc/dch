module
public import DCH.Unified.Merger.DisjointCoreWindow.PhaseFlags
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Handoff

open FingerTree24Mut (Step)

def init : Step R_win 10 := .seqList [
  .copy (win 1) (win 0),.copy (win 19) (cell 33),.clear (cell 3),.clear (cell 9),
  .clear (cell 29),.clear (cell 25),.clear (cell 31),.clear (cell 24),
  .clear (cell 2),.clear (cell 13),.clear (cell 30),
  .clear (cell 10),.clear (cell 11),.clear (cell 12)]

structure Initialized (s t : Store R_win 10) : Prop where
  head : t.reg (win 0) = s.reg (win 1)
  directory : t.reg (cell 33) = s.reg (win 19)
  initial : t.reg (cell 3) = .nil
  zero : t.reg (cell 9) = .nil
  retired : t.reg (cell 29) = .nil
  jobs : t.reg (cell 25) = .nil
  retained : t.reg (cell 31) = .nil
  forward : t.reg (cell 24) = .nil
  previous : t.reg (cell 2) = .nil
  events : t.reg (cell 13) = .nil
  spans : t.reg (cell 30) = .nil
  emit : t.reg (cell 10) = .nil ∧ t.reg (cell 11) = .nil ∧ t.reg (cell 12) = .nil
  hull : t.reg (win 20) = s.reg (win 20) ∧ t.reg (win 21) = s.reg (win 21)

variable {s t u : Store R_win 10}

theorem off (i) {j : Fin 124} (e : j.val < 32) : cell i ≠ win j := (apart e i).symm

theorem init_exec (s : Store R_win 10) :
    ∃ t, init.exec s = some t ∧ t.heap = s.heap ∧ Initialized s t := by
  let base := (((((((((((s.put (win 0) (s.reg (win 1))).put (cell 33) (s.reg (win 19))).put
    (cell 3) .nil).put (cell 9) .nil).put (cell 29) .nil).put (cell 25) .nil).put
    (cell 31) .nil).put (cell 24) .nil).put (cell 2) .nil).put (cell 13) .nil).put (cell 30) .nil)
  let t := ((base.put (cell 10) .nil).put (cell 11) .nil).put (cell 12) .nil
  have ne (j : Fin 124) (h : j ≠ 0) : win j ≠ win 0 := fun e => h (Fin.ext (congrArg (@Fin.val R_win) e))
  refine ⟨t,?_,rfl,?_⟩
  · simp [init,Step.seqList,Step.exec,t,base,Store.put,ne 19 (by decide)]
  constructor <;> simp +decide [t,base,Store.put,cells,
    apart (i:=20) (by decide),apart (i:=21) (by decide)]

theorem Initialized.move (rd : Initialized s t) (keep : Kept t u) : Initialized s u := by
  have c (i) (a : i ≠ 1) (b : i ≠ 4) := keep (cell i)
    (mt cells.mp a) (mt cells.mp b) (off _ (by decide))
  have j (i : Fin 124) (m : i.val < 32) (n : i ≠ 5) :=
    keep (win i) (apart m _) (apart m _) (fun e => n (Fin.ext (congrArg (@Fin.val R_win) e)))
  exact ⟨(j 0 (by decide) (by decide)).trans rd.head,
    (c 33 (by decide) (by decide)).trans rd.directory,(c 3 (by decide) (by decide)).trans rd.initial,
    (c 9 (by decide) (by decide)).trans rd.zero,(c 29 (by decide) (by decide)).trans rd.retired,
    (c 25 (by decide) (by decide)).trans rd.jobs,(c 31 (by decide) (by decide)).trans rd.retained,
    (c 24 (by decide) (by decide)).trans rd.forward,(c 2 (by decide) (by decide)).trans rd.previous,
    (c 13 (by decide) (by decide)).trans rd.events,(c 30 (by decide) (by decide)).trans rd.spans,
    ⟨(c 10 (by decide) (by decide)).trans rd.emit.1,(c 11 (by decide) (by decide)).trans rd.emit.2.1,
      (c 12 (by decide) (by decide)).trans rd.emit.2.2⟩,
    (j 20 (by decide) (by decide)).trans rd.hull.1,(j 21 (by decide) (by decide)).trans rd.hull.2⟩

end Handoff

end DCH.Unified.Merger.DisjointCoreWindow
