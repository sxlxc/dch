module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Routine
public import DCH.Machine.Call
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine HeapFrame DisjointCore DisjointCoreBack MergerBands
open RenewPrep
open TieBookWrapper (Heap Mem Split)
open scoped Classical
set_option maxRecDepth 2048

/-- The six producer banks and the local specification for one renewal preparation. -/
structure Preparation (j : Fin 10) (high : Bool) (s : Mem) where
  c : Mem
  l : Mem
  v : Mem
  m : Mem
  g : Mem
  b : Mem
  retired : Heap
  base : Heap
  vs : List Loc
  w : Renew.Window
  cs : List Cut
  kept : List Cut
  hook : Slab.Hook
  after_ : Word
  input : Input j high s c l v m g b retired base vs w cs kept hook after_

namespace Preparation
variable {j : Fin 10} {high : Bool} {s : Mem} (a : Preparation j high s)

def work := workStore a.c.reg a.l.reg a.v.reg a.m.reg a.g.reg a.b.reg s.heap
def cost := prepCost a.w a.cs

theorem exists_result :
    ∃ (t : Store PrepWidth 10) (p : Slab.Plan),
      (prepareRenew j high).Runs (Banks.store a.work.reg (fun _ => .nil) s.heap) t a.cost
        (s.size+a.w.size) ∧ p.vs = a.vs ∧ p.w = a.w ∧ p.old = a.cs.map Cut.addr ∧
      p.hook = a.hook ∧ p.after_ = a.after_ ∧ slabStore t = ⟨p.args,t.heap⟩ ∧
      Slab.Ready p t.heap (trimmed a.base a.vs) :=
  prepareRenew_runs a.input

def output := a.exists_result.choose
def plan := a.exists_result.choose_spec.choose

theorem spec :
    (prepareRenew j high).Runs (Banks.store a.work.reg (fun _ => .nil) s.heap) a.output a.cost
        (s.size+a.w.size) ∧ a.plan.vs = a.vs ∧ a.plan.w = a.w ∧ a.plan.old = a.cs.map Cut.addr ∧
      a.plan.hook = a.hook ∧ a.plan.after_ = a.after_ ∧
      slabStore a.output = ⟨a.plan.args,a.output.heap⟩ ∧
      Slab.Ready a.plan a.output.heap (trimmed a.base a.vs) :=
  a.exists_result.choose_spec.choose_spec

theorem arg (i : Fin Slab.Width) : a.output.reg (outputPort i) = a.plan.args i :=
  congrFun (congrArg Store.reg a.spec.2.2.2.2.2.2.1) i

theorem cost_linear : a.cost ≤ 80 + 32*a.plan.w.size + 5*a.plan.old.length := by
  have w := a.spec.2.2.1
  have old := congrArg List.length a.spec.2.2.2.1
  simp only [List.length_map] at old
  rw [w,old]
  unfold cost prepCost scratchCost Renew.Window.size
  omega

theorem cost_linear_inputs :
    a.cost ≤ 80 * (1+a.vs.length+a.w.markers.length+(a.cs++a.kept).length+a.w.gaps.length) :=
  (prepCost_linear a.input).1

end Preparation

end DCH.Unified.Merger.PhysMergerFinal.BackChain
