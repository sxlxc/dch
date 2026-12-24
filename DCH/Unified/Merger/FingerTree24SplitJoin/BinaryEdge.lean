module

public import DCH.Unified.Merger.FingerTree24SplitJoin.BoundaryCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- The child on the boundary is extracted with the sole separator. The
other child survives underneath the now unary parent. -/
structure BinaryEdge (side : Bool) (h H : ℕ) where
  ctx : NPath (h+1) H
  host : ℕ
  piece : NTree h
  child : NTree h
  sep : Item
  edge : (if side then ctx.rightLevel (h+1) else ctx.leftLevel (h+1)) = []

namespace BinaryEdge
variable {h H : ℕ} {side : Bool} (e : BinaryEdge side h H)

def node := if side then fork e.host e.child e.sep e.piece else fork e.host e.piece e.sep e.child
def tree := e.ctx.plug e.node
def rem := e.ctx.underItems e.child
def remKeys := e.ctx.underAllAddrs e.host e.child
def beforeItems := if side then e.rem else e.piece.inOrder
def afterItems := if side then e.piece.inOrder else e.rem

def path : NPath h H :=
  if side then .up e.host [e.sep] [] [e.child] [] rfl rfl (by simp) (by simp) e.ctx
  else .up e.host [] [e.sep] [] [e.child] rfl rfl (by simp) (by simp) e.ctx

def focus : Focus e.tree e.piece.firstItem h :=
  ⟨e.path,e.piece,by cases side <;> rfl,e.piece.firstItem_mem_inOrder⟩

theorem onSide : e.focus.onSide := by
  have emp := (outside_empty e.ctx side e.edge).2 h
  cases side <;> simp at emp
  · exact .inl (by simp [focus,path,NPath.leftLevel,emp])
  · exact .inr (by simp [focus,path,NPath.rightLevel,emp])

theorem order : e.tree.inOrder = e.beforeItems ++ [e.sep] ++ e.afterItems := by
  rw [tree,e.ctx.plug_inOrder]
  have emp := (outside_empty e.ctx side e.edge).1
  cases side <;> simp at emp <;>
    simp [node,fork,NTree.inOrder,interleave,beforeItems,afterItems,
      rem,NPath.underItems,UnderFocus.inOrder,emp,List.append_assoc]

theorem perm :
    e.tree.allAddrs.Perm (e.remKeys ++ e.piece.allAddrs ++ [e.sep.addr]) := by
  refine (e.ctx.ctxAddrs_plug_perm e.node).trans ?_
  refine List.Perm.trans ?_ (((e.ctx.ctxAddrs_under_perm e.host e.child).symm.append_right _).append_right _)
  cases side
  · refine (List.Perm.append_left _ (fork_perm e.host e.piece e.sep e.child)).trans ?_
    rw [List.perm_iff_count]
    intro i
    simp only [UnderFocus.allAddrs,together,List.count_append,List.count_cons,List.count_nil]; omega
  · refine (List.Perm.append_left _ (fork_perm e.host e.child e.sep e.piece)).trans ?_
    rw [List.perm_iff_count]
    intro i
    simp only [UnderFocus.allAddrs,together,List.count_append,List.count_cons,List.count_nil]; omega

theorem credit : e.tree.credit = underCredit e.ctx e.child + e.piece.credit + 1 := by
  rw [tree,e.ctx.plug_credit]
  cases side <;> simp [node,fork,NTree.credit,degreeCredit,
    underCredit,UnderFocus.credit] <;> omega

theorem rem_ne : e.rem ≠ [] := by
  simp [rem,NPath.underItems,UnderFocus.inOrder,e.child.inOrder_nonempty]

theorem levels {a b f : Rows} (cut : Isolated e.focus a b f) (i : ℕ) (hi : i ≤ H) :
    DLLAt b (e.ctx.underLevel i e.host e.child) := by
  by_cases le : i ≤ h
  · have lv := cut.outside i le
    cases side <;> simpa [focus,path,NPath.leftLevel,NPath.rightLevel,NPath.underLevel,
      UnderFocus.levelAt,show i ≤ h+1 by omega,show i ≠ h+1 by omega,List.append_assoc] using lv
  have lv := cut.upper i hi (by omega)
  change DLLAt b ((e.ctx.plug e.node).levelAt i) at lv
  by_cases eq : i = h+1
  · subst i
    rw [e.ctx.plug_levelAt_le _ le_rfl,e.node.levelAt_self] at lv
    have rt : e.node.rootAddr = e.host := by cases side <;> rfl
    simpa [rt,NPath.underLevel,UnderFocus.levelAt] using lv
  · rw [e.ctx.plug_levelAt_gt _ (by omega)] at lv
    simpa [NPath.underLevel,show ¬i ≤ h+1 by omega] using lv
end BinaryEdge
