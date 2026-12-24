module

public import DCH.Unified.Merger.SiteWorklist.Strip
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

def prepare (b : Bool) : Splitter.Micro := .seqList [
  .read (finger b) 9 6,.read 6 8 7,.read 7 (field b) 1,
  .read 7 (if b then 3 else 2) 5,.read 7 (if b then 5 else 4) 4,.clear 3]

def outer (b : Bool) := Splitter.ClosedTree.seq
  (liftCode ((prepare b).toRoutine 27)) (Ray.scan b)

structure Scanned (s t : Splitter.Mem) (x : Item) (d : Strip) : Prop extends Fixed s t where
  pivot : t.reg 6 = x.payload
  atEnd : t.reg 1 = t.reg 5 ↔ d.rest = []
  cur : t.reg 1 = Ray.front d.stop d.rest
  prev : t.reg 3 = Ray.previous d.incoming .nil d.outer
  nil : t.reg 29 = .nil

variable {s : Splitter.Mem} {xs ys : List Item} {p : ℕ} {h f : Rows 10}
    {d : Strip} {b : Bool} {x : Item}

theorem rest_chain {vs stop} (a : Ray.Chain f b stop vs) (ray : SymShortcut) :
    Ray.Chain f b stop (Ray.remainder ray vs) := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    cases e : strictlyAbove v.point ray
    · simpa [Ray.remainder,e] using a
    simpa [Ray.remainder,e] using ih a.2.2

theorem outer_runs (tree : OpenTreeRep s xs p h f) (ord : order b xs = x::ys)
    (store : d.Stored s.heap b x) (go : s.reg 29 ≠ .nil) :
    ∃ t, Run (outer b) s t (Ray.fee*d.paid+13) s.size ∧ Scanned s t x d := by
  obtain ⟨ptr,mem⟩ := head tree ord
  obtain ⟨row,lk,_,pay⟩ := tree.lookup mem
  change row 9 = x.payload at pay
  obtain ⟨_,ch,i,r,j,u,ip,rd,jp,read,start,stop,ln⟩ := store
  let a := (((((s.put 6 x.payload).put 7 (.ptr j)).put 1 (Ray.front d.stop d.outer)).put
    5 d.stop).put 4 (u (if b then 5 else 4))).put 3 .nil
  have ev : (prepare b).exec s = some a := by
    simp +decide [prepare,Step.seqList,Step.exec,Store.put,a,ptr,lk,pay,ip,rd,jp,read,start,stop]
  have run : ((prepare b).toRoutine 27).Runs s a 11 s.size := (Step.sound _ _ ev).1
  have line : MergerReplace.Probe.Line a.heap (a.reg 4) d.incoming := by
    rw [show a.reg 4 = _ from (show a.reg 4 = u (if b then 5 else 4) from rfl)]
    exact ln
  obtain ⟨t,scan,⟨heap,k⟩,cur,prev,nil⟩ := Ray.scan_runs (s:=a) ch rfl line rfl tree.null go
  have sz : a.size = s.size := rfl
  refine ⟨t,((lifted run).seq scan).mono (by unfold Strip.paid Strip.rest;omega)
    (by omega),⟨⟨heap,?_⟩,k 6 (by decide) (by decide) (by decide) (by decide),?_,cur,prev,nil⟩⟩
  · intro i hi
    rw [k i (by omega) (by omega) (by omega) (by omega)]
    simp [a,Store.put,show i ≠ 1 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,
      show i ≠ 5 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega]
  rw [cur,k 5 (by decide) (by decide) (by decide) (by decide)]
  exact front_eq (rest_chain ch _)

end Inversion

end DCH.Unified.Merger.SiteWorklist
