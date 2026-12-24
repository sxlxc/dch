module
public import DCH.Unified.Merger.SpineCore.CompareLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Compare
open Physical.BridgeCode (Script ops Atom)
open Shadow
open SymbolicCreate (TaggedPointRow)

def choose (dir : Bool) : Shadow.Code :=
  .branch (.equal 5 11) (columnTest dir true) (columnTest dir false)

def probe (high useExit dir : Bool) : Shadow.Code :=
  .seq (prepareArgs high useExit)
    (.seq (.atom (.assignment (.clear 11))) (choose dir))

variable {s : Mem} {b : BoundRec} {w : Args} {high useExit : Bool} {v : Loc}

theorem choose_exec (dir : Bool) (ready : Ready s w) (q : Has s 0 v.point)
    (nil : s.reg 11 = .nil) : Returns (choose dir) s (w.test dir v) := by
  obtain ⟨a,c,d,e⟩ := ready
  have eq : (Comparison.equal 5 11).target s = some (w.r.map Loc.point).isNone := by
    cases h : w.r with
    | none =>
      rw [h] at e
      have nil5 : s.reg 5 = .nil := e
      simp [Comparison.target,nil,nil5]
    | some r =>
      rw [h] at e
      have ne : s.reg 5 ≠ .nil := Has.nonempty (show Has s 5 r.point from e)
      simp [Comparison.target,nil,ne]
  obtain ⟨t,run,st,out⟩ := column_exec (high:=dir) q a c d e
  refine ⟨t,?_,st,out⟩
  rw [choose,Script.exec,eq,Option.bind_some]
  cases h : (w.r.map Loc.point).isNone <;> rw [h] at run <;> exact run

theorem probe_exec (dir : Bool) (cur : s.reg 13 = .ptr b.addr) (query : s.reg 0 = .ptr v.cache)
    (cache : CachedAt s.heap v) (rd : Bound s.heap b) (src : Input s.heap b high useExit w) :
    ∃ t, (probe high useExit dir).exec s = some t ∧ t.heap = s.heap ∧
      t.reg 14 = bit (w.test dir v) := by
  obtain ⟨u,go,eq,same,ha,hb,hq,hr⟩ := prepare_exec cur rd src
  have stable := (Stable.refl u).put 11 .nil (by decide)
  have hv : Has u 0 v.point := has (same.trans query) (eq.symm ▸ cache)
  obtain ⟨t,out,k,res⟩ := choose_exec (s:=u.put 11 .nil) (w:=w) (v:=v) dir
    ⟨ha.move stable,hb.move stable,hq.move stable,hr.move stable⟩ (hv.move stable) rfl
  refine ⟨_,?_,k.heap.trans eq,res⟩
  rw [probe,Script.exec,go,Option.bind_some]
  exact out

def routine (high useExit dir : Bool) := (probe high useExit dir).code 8

theorem probe_runs (dir : Bool) (cur : s.reg 13 = .ptr b.addr) (query : s.reg 0 = .ptr v.cache)
    (cache : CachedAt s.heap v) (rd : Bound s.heap b) (src : Input s.heap b high useExit w) :
    ∃ t, (routine high useExit dir).Runs s t (probe high useExit dir).cost s.size ∧
      t.heap = s.heap ∧ t.reg 14 = bit (w.test dir v) := by
  obtain ⟨_,go,eq,res⟩ := probe_exec dir cur query cache rd src
  exact ⟨_,(Script.sound _ 8 go).1,eq,res⟩

end Compare

end DCH.Unified.Merger.SpineCore.Init
