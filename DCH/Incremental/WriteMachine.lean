module

public import DCH.Columns.TreeInsert
public import DCH.Incremental.BatchEdit
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Native publication of a new vertex or of a changed pair of incident
links in the incremental upper chain. The returned index represents the
exact balanced tree used by the verified functional insertion algorithm. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.WriteMachine
open Columns.TreeMachine PointerMachine RBTree RBNode Merger

@[simp] theorem contents_depth (read : Word → α) (t : Columns.TreeMachine.Tree) :
    (contents read t).depth=t.depth := by
  induction t with
  | nil => rfl
  | node c l v r il ir => simp only [contents,map,depth] at il ir ⊢;rw [il,ir]

theorem write_runs (s : Mem) (read : Word → Neighbors) (t : Columns.TreeMachine.Tree) (ids : Finset ℕ)
    (index : Index (key ∘ read) ids s.heap t) (v : Neighbors) (ptr : s.reg 0=root t)
    (data : ∃ i∈ids, s.reg 5=.ptr i) (payload : read (s.reg 5)=v) (input : s.reg 6=.scalar (key v)) :
    ∃ u w, insertion.Runs s u (insertionRate*((contents read t).depth+1)) (s.size+1) ∧
      u.reg 0=root w ∧ Index (key ∘ read) ids u.heap w ∧
      contents read w=(Incremental.write (contents read t) v).1 ∧
      (∀ i ∉ names t, i∈s.heap.keys → u.heap.lookup i=s.heap.lookup i) ∧
      (∀ i ∉ names t, i∈s.heap.keys → i∉names w) := by
  obtain ⟨u,p,word,run,root',rep,frame,apart⟩ := insertion_runs s index ptr data (by simpa only [Function.comp_apply,payload] using input)
  refine ⟨u,_,by simpa only [contents_depth] using run,root',rep,?_,frame,apart⟩
  have tree := contents_changed read key t p
  rw [word,payload] at tree
  exact tree.trans (Columns.Tree.insert_spec order v (contents read t)).1.symm

end DCH.Incremental.WriteMachine
