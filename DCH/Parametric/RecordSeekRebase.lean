module

public import DCH.Parametric.RecordRebase
public import DCH.Parametric.HierarchySeekMachine
import Mathlib.Tactic

/-! A stored page whose keys are the names for the current ticket book
can use that book for every comparison, including in descendant pages. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open PointerMachine PageCollectMachine
open scoped Classical

variable {α β : Type} {addr slot : β → ℕ} {f : α → β} {fb : Row} {tag old : Point → ℕ}
  {h : FingerTree.ReadCode.Block.Heap 4} {p : Symbolic.Page α} {i d : ℕ} {w : Word}

theorem PageSeekMachine.Stored.retag
    (ok : PageSeekMachine.Stored addr slot fb old h (Page.named tag f p) i d w) :
    PageSeekMachine.Stored addr slot fb tag h (Page.named tag f p) i d w := by
  induction p generalizing i d w with
  | tip e =>
    rw [Page.named] at ok ⊢
    cases ok with
    | tip rd raw _ ref => exact .tip rd raw (Key.named_valid tag e.lo) ref
  | fork lo hi a b l r il ir =>
    rw [Page.named] at ok ⊢
    cases ok with
    | fork cut _ read ref left right =>
      exact .fork cut (fun z m => (List.mem_append.mp m).elim
        (Key.named_valid tag a z) (Key.named_valid tag b z)) read ref (il left) (ir right)

theorem named_data {e : Item β} (mem : e∈items (Page.named tag f p)) :
    ∃v,e.data=f v := by
  induction p with
  | tip v =>
    rw [Page.named,items,List.mem_singleton] at mem
    subst e
    exact ⟨v.data,rfl⟩
  | fork lo hi a b l r il ir =>
    rw [Page.named,items,List.mem_append] at mem
    exact mem.elim il ir

theorem HierarchySeekMachine.Stored.retag {addr slot : HierarchySeekMachine.Handles} {k : ℕ}
    {t : Symbolic.Tree k}
    (ok : HierarchySeekMachine.Stored addr slot fb old h k (treeNamed tag k t) w) :
    HierarchySeekMachine.Stored addr slot fb tag h k (treeNamed tag k t) w := by
  induction k generalizing w with
  | zero =>
    rw [treeNamed] at ok ⊢
    cases ok with
    | leaf next cut _ => exact .leaf next cut (Key.named_valid tag t.2)
  | succ k ih =>
    rw [treeNamed] at ok ⊢
    cases ok with
    | node point header page below =>
      rename_i next
      refine .node (next:=next) point header (PageSeekMachine.Stored.retag (tag:=tag) (p:=t.2.dir)
        (f:=treeNamed tag k) page) ?_
      intro e he
      obtain ⟨v,same⟩ := named_data (tag:=tag) (p:=t.2.dir) (f:=treeNamed tag k) he
      have child := below e he
      rw [same] at child ⊢
      exact ih child

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
