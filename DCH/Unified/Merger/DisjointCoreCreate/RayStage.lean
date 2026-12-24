module
public import DCH.Unified.Merger.DisjointCoreCreate.RaySource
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
open MergerInit (events windows Piles)
namespace Origins
variable {I : Inputs} {s : Bank}

def candidates (b : Bool) :=
  pass MergerInit.Retain.routine (src b) (src (!b)) 0 9 11 12

structure Candidates (C : MergerInit.Retain.Caches) (I : Inputs) (b : Bool) (f h : Heap) (p q : Word) : Prop where
  piles : Piles f h [(p,2),(q,9)]
  cells : MergerInit.Retain.Stream C h p (MergerInit.Ray.stream I b)

theorem candidates_runs {C : MergerInit.Retain.Caches} {base : Heap} (input : InputsAt I s) (b : Bool)
    (a : MergerInit.Retain.Source C base s.heap)
    (opp : Renew.Cursor base (slot s (src (!b))) (MergerInit.source I (!b))) :
    ∃ t, (candidates b).Runs s t (MergerInit.Retain.rate*(1+n I b+n I (!b))+8)
      (s.size+4*n I b) ∧ Candidates C I b s.heap t.heap (slot t 11) (slot t 12) ∧ Keeps s t 11 := by
  apply pass_runs (Post:=Candidates C I b s.heap) (by decide) (by omega)
  intro x hp l r
  have first : Renew.Cursor x.heap (x.reg 0) (MergerInit.source I b) := by
    rw [hp,l];exact sourceAt input b
  have second : Renew.Cursor base (x.reg 1) (MergerInit.source I (!b)) := by
    rw [r];exact opp
  have ne : MergerInit.source I (!b) ≠ [] := by cases b <;> simp [MergerInit.source,west,east,wrap]
  obtain ⟨y,go,out⟩ := MergerInit.Retain.routine_runs first (by rw [hp];exact a) second ne
  have base : x.size = s.size := by rw [Store.size,hp];rfl
  refine ⟨y,go.mono le_rfl (by rw [base];exact le_rfl),?_,out.stream⟩
  obtain ⟨a,g,e,sep,dis,one,two⟩ := out.rows
  rw [← hp,e]
  exact .cons dis two (.cons sep one .nil)

end Origins

end DCH.Unified.Merger.DisjointCoreCreate
