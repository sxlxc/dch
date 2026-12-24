module

public import DCH.Unified.Merger.FingerTree24SplitJoin.BottomItems
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def leafLast : Step R 10 :=
  .seq (.read rRoot item2Field reg5) (.ifEq reg5 rNull
    (.seq (.read rRoot item1Field reg5) (.ifEq reg5 rNull (.read rRoot item0Field reg5) .skip)) .skip)

def readEnds : Step R 10 :=
  .seq (.ifEq rPay rNull (.read rRoot item0Field reg6) (.copy rPay reg6))
    (.ifEq reg5 rNull leafLast .skip)

variable {a f : Rows} {l r : Wing} {v : NTree 0} {m : Item} {g : Reg}

theorem leafLast_exec (ns : v.NodesStored a v.rootAddr)
    (gp : g rRoot = .ptr v.rootAddr) (gn : g rNull = .nil) :
    leafLast.exec ⟨g,a ∪ f⟩ = some ⟨Function.update g reg5 (endWord true v.inOrder),a ∪ f⟩ := by
  obtain ⟨row,hl,_,_,_,_,_,i,j,k⟩ := ns.1
  let u := Function.update g reg5 (row item2Field)
  let w := Function.update u reg5 (row item1Field)
  have e2 := Step.exec_read rRoot item2Field reg5 (s := ⟨g,a ∪ f⟩) gp (lookup_union_owned hl)
  have e1 := Step.exec_read rRoot item1Field reg5 (s := ⟨u,a ∪ f⟩) gp (lookup_union_owned hl)
  have e0 := Step.exec_read rRoot item0Field reg5 (s := ⟨w,a ∪ f⟩) gp (lookup_union_owned hl)
  have lo := v.hlo; have hi := v.hhi
  obtain ⟨x,xs,hx⟩ := List.exists_cons_of_ne_nil (show v.items ≠ [] by intro h; simp [h] at lo)
  cases xs with
  | nil =>
    have z : u reg5 = u rNull := by change row item2Field = g rNull; rw [gn,k,hx]; rfl
    have y : w reg5 = w rNull := by change row item1Field = g rNull; rw [gn,j,hx]; rfl
    have eq : Function.update w reg5 (row item0Field) = Function.update g reg5 (endWord true v.inOrder) := by
      simp [w,u,i,NTree.inOrder,hx,endWord]
    rw [← eq]
    exact Step.exec_seq e2 (Step.exec_ifEq_true z (Step.exec_seq e1 (Step.exec_ifEq_true y e0)))
  | cons y ys =>
    cases ys with
    | nil =>
      have z : u reg5 = u rNull := by change row item2Field = g rNull; rw [gn,k,hx]; rfl
      have ne : w reg5 ≠ w rNull := by change row item1Field ≠ g rNull; simp [gn,j,hx,optPtr]
      have eq : w = Function.update g reg5 (endWord true v.inOrder) := by
        simp [w,u,j,NTree.inOrder,hx,endWord]
      rw [← eq]
      exact Step.exec_seq e2 (Step.exec_ifEq_true z (Step.exec_seq e1 (Step.exec_ifEq_false ne rfl)))
    | cons z zs =>
      obtain rfl : zs = [] := by apply List.length_eq_zero_iff.mp; simp only [hx,List.length_cons] at hi; omega
      have ne : u reg5 ≠ u rNull := by change row item2Field ≠ g rNull; simp [gn,k,hx,optPtr]
      have eq : u = Function.update g reg5 (endWord true v.inOrder) := by
        simp [u,k,NTree.inOrder,hx,endWord]
      rw [← eq]
      exact Step.exec_seq e2 (Step.exec_ifEq_false ne rfl)

theorem readEnds_exec (bot : Bottom l v r m a) (io : Cursor l v r m g) :
    ∃ u, readEnds.exec ⟨g,a ∪ f⟩ = some ⟨u,a ∪ f⟩ ∧
      u reg6 = endWord false (loose l v r) ∧ u reg5 = endWord true (loose l v r) ∧
      ∀ i, i ≠ reg5 → i ≠ reg6 → u i = g i := by
  let w := Function.update g reg6 (endWord false (loose l v r))
  have ns := bot.owned.stored.1.2.1
  have first : (Step.ifEq rPay rNull (.read rRoot item0Field reg6) (.copy rPay reg6)).exec
      ⟨g,a ∪ f⟩ = some ⟨w,a ∪ f⟩ := by
    cases l with
    | empty =>
      obtain ⟨row,hl,_,_,_,_,_,i,_⟩ := ns.1
      obtain ⟨x,xs,eq⟩ := List.exists_cons_of_ne_nil v.inOrder_nonempty
      have e : row item0Field = endWord false (loose .empty v r) := by
        change row item0Field = optPtr _
        have he : v.items = x :: xs := eq
        simp [i,he,loose,Wing.pending,eq]
      apply Step.exec_ifEq_true (io.lkey.trans io.nil.symm)
      unfold w; rw [← e]; exact Step.exec_read _ _ _ io.root (lookup_union_owned hl)
    | full t x =>
      have ne : g rPay ≠ g rNull := by simp [io.lkey,io.nil,Wing.key]
      have eq : endWord false (loose (.full t x) v r) = g rPay := io.lkey.symm
      unfold w; rw [eq]; exact Step.exec_ifEq_false ne (Step.exec_copy _ _ _)
  have last : (Step.ifEq reg5 rNull leafLast .skip).exec ⟨w,a ∪ f⟩ =
      some ⟨Function.update w reg5 (endWord true (loose l v r)),a ∪ f⟩ := by
    have rk : w reg5 = r.key := io.rkey
    have nil : w rNull = .nil := io.nil
    cases r with
    | empty =>
      apply Step.exec_ifEq_true (rk.trans nil.symm)
      have eq : endWord true (loose l v .empty) = endWord true v.inOrder := by
        simp [loose,endWord,Wing.pending,List.getLast?_append,List.getLast?_eq_getLast_of_ne_nil v.inOrder_nonempty]
      rw [eq]; exact leafLast_exec ns io.root nil
    | full t x =>
      apply Step.exec_ifEq_false (by simp [rk,nil,Wing.key])
      have eq : endWord true (loose l v (.full t x)) = w reg5 := by
        simp [loose,endWord,Wing.pending,rk,Wing.key,optPtr]
      rw [eq,Function.update_eq_self]; rfl
  exact ⟨_,Step.exec_seq first last,rfl,rfl,fun i h j => by simp [w,h,j]⟩
