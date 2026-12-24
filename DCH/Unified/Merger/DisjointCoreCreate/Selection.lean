module
public import DCH.Unified.Merger.DisjointCoreCreate.Gates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerBands
open MergerInit (events windows Piles initialBands)
namespace Bands

def select := pass MergerInit.Selection.routine 11 9 10 12 13 14

def count (I : Inputs) (b : Bool) :=
  (windows (events I b)).length+(MergerInit.Ray.stream I b).length

structure Selected (I : Inputs) (b : Bool) (f h : Heap) (p q : Word) : Prop where
  piles : Piles f h [(p,2),(q,9)]
  records : Gaps.Records h p (initialBands I b)

variable {I : Inputs} {s : Bank} {b : Bool}

theorem select_runs (bounds_ : MergerInit.Selection.Bounds s.heap (slot s 9) (windows (events I b)))
    (rows : MergerInit.Selection.Candidates s.heap (slot s 11) (MergerInit.Ray.stream I b)) :
    ∃ t, select.Runs s t ((MergerInit.Selection.rate+2)*count I b+13+8)
      (s.size+count I b) ∧ Selected I b s.heap t.heap (slot t 13) (slot t 14) ∧ Keeps s t 13 := by
  apply pass_runs (Post:=Selected I b s.heap) (by decide) (by omega)
  intro x hp l r
  rw [← hp,← l] at rows
  rw [← hp,← r] at bounds_
  obtain ⟨y,go,own,rec⟩ := MergerInit.Selection.routine_runs bounds_ rows
  have base : x.size = s.size := by rw [Store.size,hp];rfl
  refine ⟨y,go.mono le_rfl (by rw [base];exact le_rfl),?_,rec⟩
  obtain ⟨a,g,e,sep,dis,one,two⟩ := own.parts
  rw [← hp,e,rows_union_assoc]
  rw [rows_disjoint_union_left] at dis
  exact .cons (rows_disjoint_union_right.mpr ⟨sep,dis.1⟩) one (.cons dis.2 two .nil)

def temps : MergerInit.Slots 19 := [(13,2),(14,9),(11,2),(12,9),(9,2),(10,9)]
def tempHeads (s : Bank) := MergerInit.heads (slot s) temps

structure Staged (I : Inputs) (b : Bool) (f : Heap) (s : Bank) : Prop where
  piles : Piles f s.heap (tempHeads s)
  records : Gaps.Records s.heap (slot s 13) (initialBands I b)
  markers : MergerInit.Selection.Candidates s.heap (slot s 11) (MergerInit.Ray.stream I b)

def stage (b : Bool) : Code := .seq (pin 8) (gates b) (.seq (pin 8) (candidates b) select)
def stageTime (I : Inputs) (b : Bool) := gateTime I b + 8 + 1 +
  (MergerInit.Sweep.rate*(1+n I b+n I (!b))+8+1+((MergerInit.Selection.rate+2)*count I b+13+8))
def space (I : Inputs) (b : Bool) :=
  n I b+n I (!b)+(events I b).length + 4*n I b + count I b

theorem stage_runs (input : InputsAt I s) (b : Bool) :
    ∃ t, (stage b).Runs s t (stageTime I b) (s.size+space I b) ∧
      Staged I b s.heap t ∧ Keeps s t 9 := by
  obtain ⟨u,one,g,save⟩ := gates_runs input b
  obtain ⟨v,two,c,prev⟩ := candidates_runs (retain input g.piles.inc save (by decide)) b
  have bd := g.cells c.piles.inc
  rw [← prev 9 (by decide)] at bd
  obtain ⟨t,three,y,last⟩ := select_runs bd c.cells
  have piles := y.piles.append (c.piles.append g.piles)
  have size := one.output_size
  have len := two.output_size
  refine ⟨t,(Routine.seq_runs _ one (Routine.seq_runs _ two three)).mono le_rfl
    (by unfold space;omega),⟨?_,y.records,?_⟩,?_⟩
  · change Piles s.heap t.heap [(slot t 13,2),(slot t 14,9),(slot t 11,2),(slot t 12,9),
      (slot t 9,2),(slot t 10,9)]
    rw [last 11 (by decide),last 12 (by decide),last 9 (by decide),last 10 (by decide),
      prev 9 (by decide),prev 10 (by decide)]
    exact piles
  · rw [last 11 (by decide)]
    exact MergerInit.candidates_mono c.cells y.piles.inc
  intro i hi
  exact (last _ (by omega)).trans ((prev _ (by omega)).trans (save i hi))

end Bands

end DCH.Unified.Merger.DisjointCoreCreate
