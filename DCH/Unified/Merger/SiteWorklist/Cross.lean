module

public import DCH.Unified.Merger.SiteWorklist.Outer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion
open PerturbCmp SymbolicApply
open Splitter (OpenTreeRep)
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
open FingerTree24Mut (C_pot_del C_del)

def innerLoad : Splitter.Micro := .seq (.copy 6 1) (.read 6 7 4)
def inner := Splitter.ClosedTree.seq (liftCode (innerLoad.toRoutine 27)) (Color.bit 4 2)
def skip := liftCode (.skip _ _)
def test := Splitter.ClosedTree.branch 1 5 inner (liftCode ((Step.clear 2).toRoutine 27))

/-- At a crossing, register 1 identifies the offending sample, 6 the
inner endpoint, 30 the preceding inner endpoint and 3 the outer predecessor. -/
def witness (x : Item) (d : Strip) :=
  if d.rest = [] then x.payload else Ray.front d.stop d.rest

structure Checked (s t : Splitter.Mem) (x : Item) (d : Strip) : Prop extends Fixed s t where
  pivot : t.reg 6 = x.payload
  cur : t.reg 1 = witness x d
  prev : t.reg 3 = Ray.previous d.incoming .nil d.outer
  nil : t.reg 29 = .nil
  bit : t.reg 2 ≠ .nil ↔ d.advance

variable {s t : Splitter.Mem} {d : Strip} {b : Bool} {x : Item}

theorem test_runs (a : Scanned s t x d) (store : d.Stored s.heap b x) :
    ∃ u, Run test t u (Color.clock+5) t.size ∧ Checked s u x d := by
  by_cases e : t.reg 1 = t.reg 5
  · have done_ := a.atEnd.mp e
    obtain ⟨i,r,ptr,lk,pt,_,_,_,_,line,self⟩ := store.1
    let y := (t.put 1 (.ptr i)).put 4 (r 7)
    let v : Ray.Vertex := ⟨i,d.pivot.point⟩
    have ev : innerLoad.exec t = some y := by
      simp +decide [innerLoad,Step.exec,y,Store.put,a.pivot,ptr,a.heap,lk]
    have pre : (innerLoad.toRoutine 27).Runs t y 3 t.size := (Step.sound _ _ ev).1
    have ey : y.heap = s.heap := a.heap
    have l : MergerReplace.Probe.Line y.heap (y.reg 4) d.pivot.edge := by
      rw [ey];exact line
    have cmp := Ray.compare_runs (s:=y) (v:=v) (b:=i) rfl
      (by rw [ey];exact ⟨r,lk,self⟩) (ey.symm ▸ pt) l
    let u := y.put 2 (Splitter.bitWord (strictlyAbove d.pivot.point d.pivot.edge))
    have sz : y.size = t.size := rfl
    refine ⟨u,(Run.yes e ((lifted pre).seq cmp)).mono (by omega) (by omega),
      ⟨⟨ey,?_⟩,a.pivot,?_,a.prev,a.nil,?_⟩⟩
    · intro j h
      simp [u,y,Store.put,show j ≠ 1 by omega,show j ≠ 2 by omega,show j ≠ 4 by omega,a.same j h]
    · simp +decide [witness,u,y,Store.put,done_,ptr]
    cases h : strictlyAbove d.pivot.point d.pivot.edge <;>
      simp [u,Store.put,h,Strip.advance,done_,Splitter.bitWord]
  have ne := mt a.atEnd.mpr e
  let u := t.put 2 .nil
  have clear : ((Step.clear 2 : Splitter.Micro).toRoutine 27).Runs t u 1 t.size :=
    (Step.sound _ _ rfl).1
  refine ⟨u,(Run.no e (lifted clear)).mono (by omega) (by simp),
    ⟨⟨a.heap,?_⟩,a.pivot,by rw [witness,ite_eq_right ne];exact a.cur,a.prev,a.nil,?_⟩⟩
  · intro j h
    exact (Function.update_of_ne (show j ≠ 2 by omega) ..).trans (a.same _ h)
  simp [Strip.advance,ne,u,Store.put]

end Inversion

end DCH.Unified.Merger.SiteWorklist
