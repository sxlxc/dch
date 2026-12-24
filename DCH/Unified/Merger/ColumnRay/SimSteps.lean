module
public import DCH.Unified.Merger.ColumnRay.SimCompare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

local macro "compile_step" : tactic => `(tactic|
  repeat first
    | apply Sim.lt
    | apply Sim.gt
    | apply Sim.branch
    | apply Sim.clear
    | apply Sim.read
    | apply Sim.copy
    | exact Sim.skip
    | (apply Sim.assoc;apply Sim.seq;apply Sim.lt)
    | apply Sim.seq
    | decide)

theorem initSim : Sim searchInitStep := by compile_step
theorem ascendSim : Sim searchAscendStep := by compile_step
theorem enterSim : Sim searchEnterStep := by compile_step
theorem pairSim : Sim searchPairStep := by compile_step
theorem pairEndSim : Sim searchPairFinishStep := by compile_step
theorem singleSim : Sim searchSingleStep := by compile_step
theorem endSim : Sim searchSingleFinishStep := by compile_step

variable {p : Step R 10} {wall : Bool} {o f : Rows} {x : ℝ} {q : Query}
  {s t : StoreCol} {r : Fin R → Word}
def machine (h : Sim p) (wall : Bool) := (h wall).choose
def price (h : Sim p) (wall : Bool) := (h wall).choose_spec.choose

structure Context (wall : Bool) (o f : Rows) (x : ℝ) (q : Query) (s : StoreCol) : Prop where
  oracle : Oracle wall o f x q
  args : q.loaded s
  heap : s.heap = o ∪ f

structure Same (s t : StoreCol) : Prop where
  heap : t.heap = s.heap
  bank : bankRegs t = bankRegs s

theorem Same.size (h : Same s t) : t.size = s.size := by simp [Store.size,h.heap]
theorem Same.trans {u} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.heap.trans a.heap,b.bank.trans a.bank⟩
theorem Context.move (c : Context wall o f x q s) (k : Same s t) :
    Context wall o f x q t := ⟨c.oracle,Query.keep c.args k.bank,k.heap.trans c.heap⟩

theorem simulate (h : Sim p) (c : Context wall o f x q s)
    (ex : p.exec ⟨image x s,o ∪ ∅⟩ = some ⟨r,o ∪ ∅⟩) :
    ∃ t, (machine h wall).Runs s t (price h wall) s.size ∧ Same s t ∧ image x t = r := by
  simp only [Finmap.union_empty] at ex
  obtain ⟨t,run,hp,k,e⟩ := (h wall).choose_spec.choose_spec c.oracle c.args c.heap ex
  exact ⟨_,run,⟨hp,k⟩,congrArg Store.reg e.symm⟩

def loop (h : Sim p) (wall : Bool) :=
  repeatWhileNeq (cell reg4) (cell rNull) (port 27) (machine h wall)

end DCH.Unified.Merger.ColumnRay.Exact
