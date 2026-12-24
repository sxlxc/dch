module
public import DCH.Unified.Merger.DisjointCoreCreate.Pass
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
open MergerInit (events windows Piles)
open SymbolicCreate (HeapSub)
namespace Bands

def boundsCode := seq finiteSweep (lift MergerInit.BandTape.routine)
def gates (b : Bool) := pass boundsCode (src b) (src (!b)) 1 10 9 10

structure Gates (I : Inputs) (b : Bool) (f h : Heap) (p q : Word) : Prop where
  piles : Piles f h [(p,2),(q,9)]
  cells : ∀ {g}, HeapSub h g → MergerInit.Selection.Bounds g p (windows (events I b))

def gateTime (I : Inputs) (b : Bool) :=
  (MergerInit.Machine.rate+3)*(n I b+n I (!b))+14+1+(21*(events I b).length+13)

variable {I : Inputs} {s : Bank}

theorem gates_runs (input : InputsAt I s) (b : Bool) :
    ∃ t, (gates b).Runs s t (gateTime I b+8)
      (s.size+n I b+n I (!b)+(events I b).length) ∧
      Gates I b s.heap t.heap (slot t 9) (slot t 10) ∧ Keeps s t 9 := by
  apply pass_runs (Post:=Gates I b s.heap) (by decide) (by omega)
  intro x hp l r
  have first : Renew.Cursor x.heap (x.reg 0) (MergerInit.source I b) := by
    rw [hp,l];exact sourceAt input b
  have second : Renew.Cursor x.heap (x.reg 1) (MergerInit.source I (!b)) := by
    rw [hp,r];exact sourceAt input (!b)
  obtain ⟨y,go,stack,_⟩ := finiteSweep_runs first second
  obtain ⟨z,run,rows,_,save⟩ := MergerInit.BandTape.runs stack.trace
  have len := go.size
  have base : x.size = s.size := by rw [Store.size,hp];rfl
  refine ⟨z,(go.then (bank run)).mono le_rfl ?_,?_,?_⟩
  · change max (x.size+n I b+n I (!b)) (y.size+(events I b).length) ≤ _
    change y.size ≤ x.size+n I b+n I (!b) at len
    omega
  · obtain ⟨k,ids,e,d,key,nd,_,path,_⟩ := stack.rows
    obtain ⟨g,as_,eq,sep,kg,ng,_,sp,_⟩ := rows.rows
    rw [save,eq,← hp]
    refine .cons sep ⟨as_,kg,ng,sp⟩ ?_
    rw [e]
    exact .cons d ⟨ids,key,nd,path⟩ .nil
  exact fun inc => MergerInit.Selection.Bounds.ofTape rows inc

def candidates (b : Bool) :=
  pass MergerInit.Sweep.routine (src b) (src (!b)) 0 9 11 12

structure Candidates (I : Inputs) (b : Bool) (f h : Heap) (p q : Word) : Prop where
  piles : Piles f h [(p,2),(q,9)]
  cells : MergerInit.Selection.Candidates h p (MergerInit.Ray.stream I b)

theorem candidates_runs (input : InputsAt I s) (b : Bool) :
    ∃ t, (candidates b).Runs s t (MergerInit.Sweep.rate*(1+n I b+n I (!b))+8)
      (s.size+4*n I b) ∧ Candidates I b s.heap t.heap (slot t 11) (slot t 12) ∧ Keeps s t 11 := by
  apply pass_runs (Post:=Candidates I b s.heap) (by decide) (by omega)
  intro x hp l r
  have first : Renew.Cursor x.heap (x.reg 0) (MergerInit.source I b) := by
    rw [hp,l];exact sourceAt input b
  have second : Renew.Cursor x.heap (x.reg 1) (MergerInit.source I (!b)) := by
    rw [hp,r];exact sourceAt input (!b)
  have ne : MergerInit.source I (!b) ≠ [] := by cases b <;> simp [MergerInit.source,west,east,wrap]
  obtain ⟨y,go,out⟩ := MergerInit.Sweep.routine_runs first second ne
  have base : x.size = s.size := by rw [Store.size,hp];rfl
  refine ⟨y,go.mono le_rfl (by rw [base];exact le_rfl),?_,out.stream⟩
  obtain ⟨a,g,e,sep,dis,one,two⟩ := out.rows
  rw [← hp,e]
  exact .cons dis two (.cons sep one .nil)

end Bands

end DCH.Unified.Merger.DisjointCoreCreate
