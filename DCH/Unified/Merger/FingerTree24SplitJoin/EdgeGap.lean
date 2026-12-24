module

public import DCH.Unified.Merger.FingerTree24SplitJoin.ForkSplit
public import DCH.Unified.Merger.FingerTree24SplitJoin.Seek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- A parent with enough remaining children to stay at its original height. -/
structure EdgeGap (side : Bool) (h H : ℕ) where
  ctx : NPath (h+1) H
  old : NTree (h+1)
  rest : NTree (h+1)
  piece : NTree h
  sep : Item
  addr : old.addr = rest.addr
  its : old.items = if side then rest.items ++ [sep] else sep :: rest.items
  cs : old.children = if side then rest.children ++ [piece] else piece :: rest.children
  edge : (if side then ctx.rightLevel (h+1) else ctx.leftLevel (h+1)) = []

theorem outside_empty {i H : ℕ} (ctx : NPath i H) (side : Bool)
    (he : (if side then ctx.rightLevel i else ctx.leftLevel i) = []) :
    (if side then ctx.rightInOrder else ctx.leftInOrder) = [] ∧
    ∀ d, (if side then ctx.rightLevel d else ctx.leftLevel d) = [] := by
  suffices ∀ {k : ℕ} (p : NPath k H), i ≤ k →
      (if side then p.rightLevel i else p.leftLevel i) = [] →
      (if side then p.rightInOrder else p.leftInOrder) = [] ∧
      ∀ d, (if side then p.rightLevel d else p.leftLevel d) = [] from this ctx le_rfl he
  clear he ctx
  intro k p
  induction p with
  | top => simp [NPath.leftInOrder,NPath.rightInOrder,NPath.leftLevel,NPath.rightLevel]
  | @up k _ _ li ri lc rc nl nr _ _ out ih =>
    intro le e
    cases side <;> simp only [Bool.false_eq_true,↓reduceIte,NPath.leftLevel,NPath.rightLevel,
      List.append_eq_nil_iff,List.flatMap_eq_nil_iff] at e ih
    · have z : lc = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => c.levelAt_nonempty le (e.2 c hc)
      obtain ⟨ho,hl⟩ := ih (by omega) e.1
      simp [NPath.leftInOrder,NPath.leftLevel,z,ho,hl,interleavePrefix]
    · have z : rc = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => c.levelAt_nonempty le (e.1 c hc)
      have y : ri = [] := List.eq_nil_of_length_eq_zero (by rw [← nr,z];rfl)
      obtain ⟨ho,hl⟩ := ih (by omega) e.2
      simp [NPath.rightInOrder,NPath.rightLevel,z,y,ho,hl,interleaveSuffix]

theorem interleave_snoc {α : Type} (cs : List (List α)) (xs : List α) (c : List α) (x : α)
    (n : cs.length = xs.length + 1) :
    interleave (cs ++ [c]) (xs ++ [x]) = interleave cs xs ++ [x] ++ c := by
  induction xs generalizing cs with
  | nil =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp n
    simp [interleave]
  | cons y ys ih =>
    cases cs with
    | nil => simp at n
    | cons b bs =>
      have le : bs.length = ys.length + 1 := by simpa using n
      simp only [List.cons_append,interleave,ih bs le,List.append_assoc]

namespace EdgeGap

variable {h H : ℕ} {side : Bool} (e : EdgeGap side h H)

def tree := e.ctx.plug e.old
def outer := e.ctx.plug e.rest

theorem levels (d : ℕ) :
    e.tree.levelAt d = if side then e.outer.levelAt d ++ e.piece.levelAt d
      else e.piece.levelAt d ++ e.outer.levelAt d := by
  have hl := (outside_empty e.ctx side e.edge).2 d
  unfold tree outer
  by_cases le : d ≤ h+1
  · rw [e.ctx.plug_levelAt_le _ le,e.ctx.plug_levelAt_le _ le]
    by_cases eq : d = h+1
    · subst d
      simp [e.old.levelAt_self,e.rest.levelAt_self,e.piece.levelAt_gt (Nat.lt_succ_self _),
        NTree.rootAddr,e.addr]
    cases side <;> simp at hl <;> simp [NTree.levelAt,eq,e.cs,hl,List.flatMap_append,List.append_assoc]
  rw [e.ctx.plug_levelAt_gt _ (by omega),e.ctx.plug_levelAt_gt _ (by omega),
    e.piece.levelAt_gt (by omega : h < d)]
  simp

theorem order :
    e.tree.inOrder = if side then sequenceOf e.outer e.sep e.piece
      else sequenceOf e.piece e.sep e.outer := by
  have hi := (outside_empty e.ctx side e.edge).1
  unfold tree outer sequenceOf
  rw [e.ctx.plug_inOrder,e.ctx.plug_inOrder]
  cases side <;> simp at hi
  · simp [NTree.inOrder,e.its,e.cs,hi,interleave]
  · simp only [↓reduceIte,hi,List.append_nil,NTree.inOrder,e.its,e.cs,List.map_append,
      List.map_singleton,interleave_snoc (e.rest.children.map NTree.inOrder) e.rest.items e.piece.inOrder e.sep (by simp [e.rest.hlen]),List.append_assoc]

theorem credit : e.outer.credit + e.piece.credit ≤ e.tree.credit + 2 := by
  have bound : degreeCredit (e.rest.items.length + 1) ≤ 2 := by
    unfold degreeCredit; split_ifs <;> omega
  unfold tree outer
  rw [e.ctx.plug_credit,e.ctx.plug_credit]
  cases side <;> simp [NTree.credit,e.cs] <;> omega

theorem perm : e.tree.allAddrs.Perm (e.outer.allAddrs ++ [e.sep.addr] ++ e.piece.allAddrs) := by
  refine (e.ctx.ctxAddrs_plug_perm e.old).trans ?_
  refine (List.Perm.append_left _ (NTree.allAddrs_branch_perm e.old)).trans ?_
  have p := (e.ctx.ctxAddrs_plug_perm e.rest).trans
    (List.Perm.append_left _ (NTree.allAddrs_branch_perm e.rest))
  refine List.Perm.trans ?_ ((p.symm.append_right _).append_right _)
  rw [List.perm_iff_count]
  intro x
  cases side <;> simp only [e.cs,e.its,↓reduceIte,Bool.false_eq_true,List.map_append,List.map_cons,
    List.map_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.count_append,
    List.count_cons,List.count_nil,e.addr] <;> omega

end EdgeGap
