module
public import DCH.Unified.Merger.DisjointCoreCreate.RayStage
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

open MergerBands Bands
open MergerInit (windows events Piles)
namespace Origins

def plan (I : Inputs) (b : Bool) :=
  groups (windows (events I b)) (MergerInit.greedy none (MergerInit.Ray.stream I b))

def select := pass routine 11 9 10 12 13 14

structure Selected (x : Data) (I : Inputs) (b : Bool) (f h : Heap) (p q : Word) : Prop where
  piles : Piles f h [(p,2),(q,9)]
  records : MergerInit.Retain.Records (book I x b) h p (plan I b)

variable {x : Data} {base : Heap} {I : Inputs} {s : Bank} {b : Bool}

theorem select_runs (cross : MergerInit.Retain.Crossings (windows (events I b)))
    (bounds_ : MergerInit.Selection.Bounds s.heap (slot s 9) (windows (events I b)))
    (rows : MergerInit.Retain.Stream (book I x b).C s.heap (slot s 11) (MergerInit.Ray.stream I b)) :
    ∃ t, select.Runs s t ((MergerInit.Selection.rate+2)*count I b+13+8)
      (s.size+count I b) ∧ Selected x I b s.heap t.heap (slot t 13) (slot t 14) ∧ Keeps s t 13 := by
  apply pass_runs (Post:=Selected x I b s.heap) (by decide) (by omega)
  intro x hp l r
  rw [← hp,← l] at rows
  rw [← hp,← r] at bounds_
  obtain ⟨y,go,own,rec⟩ := routine_runs cross bounds_ rows
  have base : x.size = s.size := by rw [Store.size,hp];rfl
  refine ⟨y,go.mono le_rfl (by rw [base];exact le_rfl),?_,rec⟩
  obtain ⟨a,g,e,sep,dis,one,two⟩ := own.parts
  rw [← hp,e,rows_union_assoc]
  rw [rows_disjoint_union_left] at dis
  exact .cons (rows_disjoint_union_right.mpr ⟨sep,dis.1⟩) one (.cons dis.2 two .nil)

structure Staged (x : Data) (I : Inputs) (b : Bool) (f : Heap) (s : Bank) : Prop where
  piles : Piles f s.heap (tempHeads s)
  records : MergerInit.Retain.Records (book I x b) s.heap (slot s 13) (plan I b)
  markers : MergerInit.Selection.Candidates s.heap (slot s 11) (MergerInit.Ray.stream I b)

def stage (b : Bool) : Bands.Code := .seq (pin 8) (gates b) (.seq (pin 8) (candidates b) select)
theorem stage_runs (input : InputsAt I s) (b : Bool)
    (cross : MergerInit.Retain.Crossings (windows (events I b)))
    (a : MergerInit.Retain.Source (book I x b).C base s.heap)
    (opp : Renew.Cursor base (slot s (src (!b))) (MergerInit.source I (!b))) :
    ∃ t, (stage b).Runs s t (stageTime I b + 39*(1+n I b+n I (!b))) (s.size+space I b) ∧
      Staged x I b s.heap t ∧ Keeps s t 9 := by
  obtain ⟨u,one,g,save⟩ := gates_runs input b
  obtain ⟨v,two,c,prev⟩ := candidates_runs (retain input g.piles.inc save (by decide)) b
    (extendSource a g.piles.inc) (by rw [save _ (by cases b <;> decide)];exact opp)
  have bd := g.cells c.piles.inc
  rw [← prev 9 (by decide)] at bd
  obtain ⟨t,three,y,last⟩ := select_runs (x:=x) cross bd c.cells
  have piles := y.piles.append (c.piles.append g.piles)
  have size := one.output_size
  have len := two.output_size
  refine ⟨t,(Routine.seq_runs _ one (Routine.seq_runs _ two three)).mono
    (by unfold stageTime;rw [show MergerInit.Retain.rate = MergerInit.Sweep.rate + 39 from rfl,Nat.add_mul];omega)
    (by unfold space;omega),⟨?_,y.records,?_⟩,?_⟩
  · change Piles s.heap t.heap [(slot t 13,2),(slot t 14,9),(slot t 11,2),(slot t 12,9),
      (slot t 9,2),(slot t 10,9)]
    rw [last 11 (by decide),last 12 (by decide),last 9 (by decide),last 10 (by decide),
      prev 9 (by decide),prev 10 (by decide)]
    exact piles
  · rw [last 11 (by decide)]
    exact MergerInit.candidates_mono c.cells.basic y.piles.inc
  intro i hi
  exact (last _ (by omega)).trans ((prev _ (by omega)).trans (save i hi))

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
