module

public import DCH.Columns.TreeErase
public import DCH.Incremental.WriteMachine
import Mathlib.Tactic

/-! Remove an obsolete upper-chain vertex from its resident index. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.WriteMachine
open Columns.TreeMachine PointerMachine RBTree RBNode Merger

theorem remove_runs (s : Mem) (read : Word → Neighbors) (t : Columns.TreeMachine.Tree) (ids : Finset ℕ)
    (index : Index (key ∘ read) ids s.heap t) (v : Neighbors) (ptr : s.reg 0=root t) (input : s.reg 6=.scalar (key v)) :
    ∃ u w,deletion.Runs s u (deletionRate*((contents read t).depth+1)) s.size ∧
      u.reg 0=root w ∧ Index (key ∘ read) ids u.heap w ∧
      contents read w=(Incremental.remove (contents read t) v).1 ∧ Outside s.heap u.heap (names t) := by
  obtain ⟨u,run,head,idx,frame⟩ := deletion_runs s (key v) index ptr input
  refine ⟨u,_,by simpa only [contents_depth] using run,head,idx,?_,frame⟩
  exact (contents_erased read key (key v) t).trans (Columns.Tree.erase_spec (order v) (contents read t)).1.symm

end DCH.Incremental.WriteMachine
