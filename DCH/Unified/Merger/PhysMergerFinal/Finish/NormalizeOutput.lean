module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeProgram
import Mathlib.Tactic

/-! One execution preserves every admissible coloring and its framing heap. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open FingerTree24SplitJoin (Rep)
open SplitterFast DisjointCoreCreate
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical
open DisjointCoreTwoPhase (traversal)

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word} {v : Regs}
  {back : Bool} {far credit : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

structure Output (s t : Mem) (es : Entries) (p : ℕ) (h f : Heap)
    (q : ℕ) (g : Heap) (work : ℕ) : Prop where
  run : Run program s t work (s.size+2*es.length+2)
  part : Split t.heap g f
  safe : Safe (t.reg 0) es q g
  firm : Firm (t.reg 0) g
  result : ∀ c, fastSplitter.closed (s.reg 0) es c p h → Normal.Result (t.reg 0) es c q g
  cost : work + rate_sp*q ≤ rate_sp*p + fee

private theorem state_eq {u : Mem} {n m k j : ℕ}
    (a : Run program s t n m) (b : Run program s u k j) : t = u := by
  obtain ⟨v,go⟩ := a (fun _ => .nil)
  obtain ⟨w,run⟩ := b (fun _ => .nil)
  obtain ⟨_,eq,one,_⟩ := go.call
  obtain ⟨_,other,two,_⟩ := run.call
  have tag := eq.symm.trans ((congrArg program.memory (one.unique two).1).trans other)
  simpa using congrArg base tag

private theorem heap_eq (left : Split h a f) (right : Split h b f) : a = b := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · rw [Finmap.lookup_eq_none.mpr (fun n => left.sep _ n m),
      Finmap.lookup_eq_none.mpr (fun n => right.sep _ n m)]
  have eq : a ∪ f = b ∪ f := left.eq.symm.trans right.eq
  rw [Finmap.union_comm_of_disjoint left.sep,Finmap.union_comm_of_disjoint right.sep] at eq
  rw [← Finmap.lookup_union_right (s₁:=f) (s₂:=a) m,eq,Finmap.lookup_union_right m]

theorem program_runs (tree : fastSplitter.closed (s.reg 0) es c p h) (sp : Split s.heap h f) :
    ∃ t g q work, Output s t es p h f q g work := by
  by_cases fresh : ∃ t g q work, Run program s t work (s.size+2*es.length+2) ∧
      Split t.heap g f ∧ Fresh (t.reg 0) es q g ∧ work + rate_sp*q ≤ rate_sp*p + fee
  · obtain ⟨t,g,q,work,go,part,one,cost⟩ := fresh
    exact ⟨_,_,_,_,go,part,one.safe,firm_single one.2,fun d _ => one.result d,cost⟩
  have once (d) (tr : fastSplitter.closed (s.reg 0) es d p h) :
      ∃ t g work, Run program s t work (s.size+2*es.length+2) ∧
        Split t.heap g f ∧ Safe (t.reg 0) es p g ∧ Firm (t.reg 0) g ∧ Normal.Result (t.reg 0) es d p g ∧
        work + rate_sp*p ≤ rate_sp*p + fee := by
    obtain ⟨t,g,q,work,go,part,after_,cost⟩ := execute tr sp
    rcases after_ with one|⟨rfl,ok,firm,r⟩
    · exact (fresh ⟨_,_,_,_,go,part,one,cost⟩).elim
    exact ⟨_,_,_,go,part,ok,firm,r,cost⟩
  obtain ⟨t,g,work,go,part,ok,firm,_,cost⟩ := once c tree
  refine ⟨_,_,_,_,go,part,ok,firm,?_,cost⟩
  intro d tr
  obtain ⟨u,a,_,run,split,_,_,rep,_⟩ := once d tr
  obtain rfl := state_eq go run
  obtain rfl := heap_eq part split
  exact rep

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
