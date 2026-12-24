module

public import DCH.Parametric.TicketTreeAllocate
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Allocate exactly one ticket record and insert its stable address.
Rebalancing has its own one-row peak allowance. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


def newPoint : Program :=
  .seq 0 allocate (.seq 0 ((save true).code 0) (pointProbe.insertion.bank 3))

structure Ready (s : Work) (d : Directory) (b : TicketBook) (p : Point) : Prop where
  valid : At s.heap d b
  rt : s.reg 0=root d.tree
  located : ∃ i∈d.ids, counters s b.next (.ptr i) ∧ d.read (.ptr i)=(toLex p,b.tag p)

theorem new_runs {d b p} (s : Work) (rep : At s.heap d b) (input : Input s.base b d p) :
    ∃ t e, newPoint.Runs s t (toll d+22) (s.size+2) ∧
      Ready t e (b.push p) p ∧ Change s.heap t.heap d e := by
  obtain ⟨a,alloc,inA,ptr,inserted⟩ := allocate_runs s input
  obtain ⟨u,save_,inU,heap,kept,bank⟩ := save_runs a inA true
  let i := MakeRecord.fresh s.heap
  obtain ⟨w,e,go,root_,ok,change,member,rd⟩ :=
    rep.publish (fresh_free s.heap) u.base p (kept.trans ptr)
      (heap.trans inserted) inU.rt inU.coord
  have call := pointProbe.insertion.bank_runs u.extra go
  rw [Store.extend_base] at call
  let t := w.extend u.extra
  have main := Routine.seq_runs 0 alloc (Routine.seq_runs 0 save_ call)
  have cap : a.size≤s.size+1 := alloc.output_size
  have size : u.base.size=a.size := congrArg (fun h => h.keys.card) heap
  have written : (b.push p).tag p=b.next := by
    simp [TicketBook.tag,TicketBook.push,LineMap.read_write]
  refine ⟨t,e,main.mono (by omega) ?_,⟨ok,?_,i,member,?_,?_⟩,change⟩
  · omega
  · change t.base.reg 0=_
    rw [show t.base=w from Store.base_extend ..]
    exact root_
  · have same (j : Fin 3) : t.extra j=u.extra j := by simp [t,Store.extra,Store.extend]
    rw [ptr] at bank
    exact ⟨(same 0).trans bank.1,(same 1).trans bank.2.1,(same 2).trans bank.2.2⟩
  · rw [written]
    exact rd

end DCH.Parametric.Outer.Catalog.TicketTree
