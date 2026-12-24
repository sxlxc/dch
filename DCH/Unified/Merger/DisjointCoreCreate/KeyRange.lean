module
public import DCH.Unified.Merger.DisjointCoreCreate.KeyOrder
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

namespace Payload

def step : Micro := .seqList [.read 0 2 4,.read 4 0 5,.read 0 1 0]
def square : TieBookWrapper.Code := Assignment.routine (.arithmetic .mul 5 5 6) 10
def add : TieBookWrapper.Code := Assignment.routine (.arithmetic .add 2 6 2) 10
def advance : TieBookWrapper.Code := .seq 8 (step.toRoutine 8) (.seq 8 square add)
def loop := repeatWhileNeq 0 3 8 advance
def range : TieBookWrapper.Code :=
  .seq 8 ((Step.seq (.const 1 2) (.clear 3)).toRoutine 8) loop

variable {s : Mem} {v : Loc} {vs : List Loc} {a : ℝ}

theorem advance_runs (path : Cuts.path s.heap (v::vs)) (ptr : s.reg 0 = .ptr v.addr)
    (acc : s.reg 2 = .scalar a) :
    ∃ t, advance.Runs s t 9 s.size ∧ t.heap = s.heap ∧ t.reg 0 = first vs ∧
      t.reg 2 = .scalar (a+v.point.pt.1*v.point.pt.1) ∧ t.reg 3 = s.reg 3 := by
  obtain ⟨⟨_,lk,n,c⟩,⟨_,rd,x,_⟩,_⟩ := path
  let y := v.point.pt.1
  let t := ((s.put 4 (.ptr v.cache)).put 5 (.scalar y)).put 0 (first vs)
  let u := t.put 6 (.scalar (y*y))
  have one : (step.toRoutine 8).Runs s t 5 s.size :=
    (Step.sound _ _ (by simp +decide [step,Step.seqList,Step.exec,t,y,Store.put,ptr,lk,c,rd,x,n])).1
  have two : square.Runs t u 1 s.size := by
    apply Assignment.runs
    simp +decide [Assignment.eval,Arithmetic.eval,u,t,Store.put]
  have three : add.Runs u (u.put 2 (.scalar (a+y*y))) 1 s.size := by
    apply Assignment.runs
    simp +decide [Assignment.eval,Arithmetic.eval,u,t,Store.put,acc]
  refine ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two three)).mono le_rfl
    (max_le le_rfl (max_le le_rfl le_rfl)),rfl,?_,?_,?_⟩
  all_goals simp +decide [u,t,Store.put,y]

theorem loop_runs (path : Cuts.path s.heap vs) (cur : s.reg 0 = first vs)
    (acc : s.reg 2 = .scalar a) (pos : 1 ≤ a) (nil : s.reg 3 = .nil) :
    ∃ t r, loop.Runs s t (11*vs.length+1) s.size ∧ t.heap = s.heap ∧
      t.reg 2 = .scalar r ∧ a ≤ r ∧ Brackets r vs := by
  induction vs generalizing s a with
  | nil =>
    have e : s.reg 0 = s.reg 3 := cur.trans nil.symm
    exact ⟨s,a,whileNeq_done e,rfl,acc,le_rfl,by linarith,by simp⟩
  | cons v vs ih =>
    have ne : s.reg 0 ≠ s.reg 3 := by rw [cur,nil];simp [first,front,optPtr]
    obtain ⟨u,one,hp,hd,num,k⟩ := advance_runs path cur acc
    have inc := mul_self_nonneg v.point.pt.1
    obtain ⟨t,r,two,eq,e,lo,pr,br⟩ :=
      ih (by rw [hp];exact path.2.2) hd num (by linarith) (k.trans nil)
    have sz := one.output_size
    refine ⟨_,_,(whileNeq_step ne one two).mono (by rw [List.length_cons];omega)
      (by omega),eq.trans hp,e,by linarith,pr,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · constructor <;> nlinarith [sq_nonneg (y.point.pt.1 + 1/2),sq_nonneg (y.point.pt.1 - 1/2)]
    exact br _ m

theorem range_runs (path : Cuts.path s.heap vs) (cur : s.reg 0 = first vs) :
    ∃ t r, range.Runs s t (11*vs.length+5) s.size ∧ t.heap = s.heap ∧
      t.reg 2 = .scalar r ∧ Brackets r vs := by
  let u := (s.put 2 (.scalar 1)).put 3 .nil
  have one : ((Step.seq (.const 1 2) (.clear 3)).toRoutine 8).Runs s u 3 s.size :=
    (Step.sound _ _ rfl).1
  obtain ⟨t,r,two,hp,e,_,pr⟩ := loop_runs (s:=u) (a:=1) path cur rfl le_rfl rfl
  exact ⟨_,_,(Routine.seq_runs 8 one two).mono (by omega) (max_le le_rfl le_rfl),hp,e,pr⟩

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
