module

public import DCH.Parametric.TicketTreeCompare
import Mathlib.Tactic

/-! Use the point comparison for slot search. The search reverses the live
path, preserving the payload records and the two input registers. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


def step : Code := .branch (.equal 0 15) finishSearch
  (.seq fetch (test finishSearch (suspend false) (suspend true)))

theorem fetched_reg (s : Mem) (a : ℕ) (x : Key) (j : Fin 16) (h : 5≤j.val) :
    (fetched s a x).reg j=s.reg j := by
  have n1 : j≠1 := by intro e;subst j;contradiction
  have n2 : j≠2 := by intro e;subst j;contradiction
  have n3 : j≠3 := by intro e;subst j;contradiction
  simp [fetched,Store.put,n1,n2,n3]

def pointProbe : Probe Key where
  field := fields
  arg := args
  body := step
  missing := by
    intro s start null
    simp [step,Script.exec,Comparison.target,start,null,finishSearch,Merger.Physical.BridgeCode.set,
      assign,Atom.exec,Assignment.eval]
  hit := by
    intro s c l v r a rec k ptr rd data words first arg null
    have load_ := fetch_exec (l:=l) (r:=r) ptr rd data words first
    have notNil : (Comparison.equal 0 15).target s=some false := by simp [Comparison.target,ptr,null]
    let z := (fetched s a k).put 12 (.scalar 1)
    refine ⟨z,?_,rfl,rfl,rfl,rfl,?_⟩
    · rw [step,Script.exec,notNil]
      change (Script.seq fetch _).exec s=_
      rw [Script.exec,load_,Option.bind_some,test_exec _ _ _ _ arg,ite_eq_left rfl]
      rfl
    · intro j hj _ n12
      exact (Function.update_of_ne n12 ..).trans (fetched_reg s a k j hj)
  follow := by
    intro s f t a rec k x ptr rd data words first arg null diff chosen
    have load_ := fetch_exec ptr rd data words first
    have notNil : (Comparison.equal 0 15).target s=some false := by simp [Comparison.target,ptr,null]
    obtain ⟨u,ev,rt,head,heap,save⟩ := suspend_exec (fetched s a x) f t (s.reg 4) rd ptr rfl
    refine ⟨u,?_,rt,head,heap,fun j hj n9 => (save _ hj n9).trans (fetched_reg s a x j hj)⟩
    rw [step,Script.exec,notNil]
    change (Script.seq fetch _).exec s=_
    rw [Script.exec,load_,Option.bind_some,test_exec _ _ _ _ arg,ite_eq_right diff]
    by_cases lt : k<x <;> simp [lt] at chosen <;> rw [chosen] at ev <;> simpa [lt] using ev

end DCH.Parametric.Outer.Catalog.TicketTree
