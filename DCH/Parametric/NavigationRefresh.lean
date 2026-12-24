module

public import DCH.Parametric.NavigationSidecar
import Mathlib.Tactic

/-! Rebuild and package the historical index of a repaired resident
from the resident's published geometric query root. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRefresh
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open NavigationTraversal (Canonical)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open PageCollectMachine (items)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 41 4
abbrev Code := Script 41 4
def arityArg : Code := assign (.copy 40 23)
def program : Routine 41 4 := .seq 0 (NavigationTraversal.rebuild.bank 1)
  (.seq 0 (arityArg.code 0) (NavigationSidecar.program.bank 9))

theorem refresh_runs {α : Type} (addr slot : α→ℕ) (s : Mem) (store : RecordKeys.Store α) {fb tag root}
    (old : Stored (fun c => addr c.data) s.heap (QueryPageMachine.directory store.dir) root)
    (ptr : s.reg 0=.ptr root) (arity : s.reg 40=.scalar (store.arity:ℝ))
    (canon : Canonical store.dir) (bounds : ∀ e∈items store.dir,NavigationBuildMachine.Bounds addr slot fb tag s.heap e) :
    let n := NavigationTraversal.count store.dir
    ∃ u side lo hi,program.Runs s u (236*n+117) (s.size+4+6*n) ∧ u.reg 0=.ptr lo ∧ u.reg 21=.ptr hi ∧
      u.reg 22=.ptr side ∧ NavigationSidecar.At addr slot fb tag u.heap store side lo hi ∧
      Kept s.heap u.heap ∧ u.size≤s.size+4+6*n := by
  let n := NavigationTraversal.count store.dir
  obtain ⟨m,j,written,arg,built,keep,size⟩ := NavigationTraversal.rebuild_runs addr slot (s.base (K:=1)) store.dir old ptr canon bounds
  let b := m.extend (s.extra (K:=1) (R:=40))
  have run := NavigationTraversal.rebuild.bank_runs (s.extra (K:=1) (R:=40)) written
  rw [Store.extend_base] at run
  let v := b.put 23 (.scalar (store.arity:ℝ))
  have prep : arityArg.exec b=some v := by simp [arityArg,assign,Script.exec,Atom.exec,Assignment.eval,v,
    show b.reg 40=.scalar (store.arity:ℝ) from arity]
  obtain ⟨a,side,lo,hi,make,left,right,at_,rep,back,sz⟩ := NavigationSidecar.make_runs addr slot (v.base (K:=9)) store built arg rfl
  let u := a.extend (v.extra (K:=9) (R:=32))
  have call := NavigationSidecar.program.bank_runs (v.extra (K:=9) (R:=32)) make
  rw [Store.extend_base] at call
  have tr := Routine.seq_runs 0 run (Routine.seq_runs 0 (arityArg.sound 0 prep).1 call)
  have bs : b.size≤s.size+1+6*n := size
  have us : u.size=b.size+3 := sz
  refine ⟨u,side,lo,hi,tr.mono ?_ ?_,left,right,at_,rep,fun i row rd => back _ _ (keep i row rd),?_⟩
  · change 236*n+34+1+(1+1+80)≤236*n+117;omega
  · change max (s.size+1+6*n) (max b.size (b.size+3))≤s.size+4+6*n;omega
  · change u.size≤s.size+4+6*n;omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRefresh
