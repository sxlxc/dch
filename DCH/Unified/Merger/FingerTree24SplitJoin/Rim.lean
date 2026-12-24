module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Unhead
public import DCH.Unified.Merger.FingerTree24SplitJoin.Identify
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

variable {h H : ℕ} {side : Bool} {t : NTree H}

theorem Edge.peel (e : Edge side t h) (lt : h < H) :
    (∃ b : BinaryEdge side h H, b.tree = t ∧ b.piece = e.sub) ∨
    ∃ w : EdgeGap side h H, w.tree = t ∧ w.piece = e.sub := by
  obtain ⟨ctx,sub,plug,_,levels⟩ := e
  cases ctx with
  | top => omega
  | @up h H host li ri lc rc nl nr lo hi out =>
    have here := levels h lt.le
    have up := levels (h+1) lt
    have bd : (if side then out.rightLevel (h+1) else out.leftLevel (h+1)) = [] := by
      cases side <;> simp [NPath.leftLevel,NPath.rightLevel] at up ⊢
      · exact up.1
      · exact up.2
    let old : NTree (h+1) := ⟨host,li ++ ri,lc ++ [sub] ++ rc,by simpa using lo,by simpa using hi,
      by simp; omega⟩
    have its := old.hlo
    obtain ⟨x,xs,eq,len⟩ := peel_slot side old.items its
    obtain ⟨kids,cs,nc⟩ : ∃ kids, (old.children = if side then kids ++ [sub] else sub :: kids) ∧
        kids.length = old.items.length := by
      cases side <;> simp [NPath.leftLevel,NPath.rightLevel] at here
      · have emp : lc = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc =>
          c.levelAt_nonempty le_rfl (here.2 c hc)
        exact ⟨rc,by simp [old,emp],by simp [old]; simp [emp] at nl; omega⟩
      · have emp : rc = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc =>
          c.levelAt_nonempty le_rfl (here.1 c hc)
        exact ⟨lc,by simp [old,emp],by simp [old]; simp [emp] at nr; omega⟩
    change out.plug old = t at plug
    have cap := old.hhi
    by_cases emp : xs = []
    · left
      subst xs
      obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (by simp at len; omega : kids.length = 1)
      let b : BinaryEdge side h H := ⟨out,old.addr,sub,c,x,bd⟩
      have same : b.node = old := by
        suffices ∀ v : NTree (h+1), v.items = [x] →
            v.children = (if side then [c,sub] else [sub,c]) →
            (if side then fork v.addr c x sub else fork v.addr sub x c) = v from
          this old (by simpa using eq) (by simpa using cs)
        intro v a b'
        cases side <;> cases v <;> dsimp at a b' <;> subst_vars <;> rfl
      exact ⟨b,(congrArg out.plug same).trans plug,rfl⟩
    · right
      let rest : NTree (h+1) := ⟨old.addr,xs,kids,List.length_pos_iff.mpr emp,by omega,by omega⟩
      exact ⟨⟨out,old,rest,sub,x,rfl,eq,cs,bd⟩,plug,rfl⟩
