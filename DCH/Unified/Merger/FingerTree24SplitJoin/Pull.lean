module

public import DCH.Unified.Merger.FingerTree24SplitJoin.ReadRim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def wideDetach (side : Bool) : Prog24 :=
  Routine.seq rGuard ((detachPiece side).toRoutine rGuard) partPair

def pull (side : Bool) : Prog24 := Routine.seq rGuard ((readRim side).toRoutine rGuard)
  (choose reg6 (restore side) (wideDetach side))

def pullCost := 120 + 3 * C_pot_split + (detachPiece true).cost + (detachPiece false).cost +
  pairCost 0 + (sever rItem rPay).cost

def levelCost := 24 + cutPairStep.cost + 2

variable {h H : ℕ} {side : Bool} {g : Reg} {a f : Rows} {t : NTree H}

theorem EdgeGap.pull_runs (e : EdgeGap side h H)
    (ns : e.tree.NodesStored a e.tree.rootAddr) (nd : e.tree.allAddrs.Nodup)
    (keys : a.keys = e.tree.allAddrs.toFinset) (di : DLLAt a e.tree.allItemAddrs)
    (dl : ∀ i ≤ H, DLLAt a (e.tree.levelAt i)) (df : a.Disjoint f)
    (sort : List.Pairwise (· < ·) (e.tree.inOrder.map Item.key))
    (gr : g rRoot = .ptr e.tree.rootAddr) (gp : g reg4 = .ptr e.piece.rootAddr) :
    ∃ u q k, (pull side).Runs ⟨g,a ∪ f⟩ u k (a ∪ f).keys.card ∧
      Apart e.first.inOrder e.sep e.second.inOrder q f u ∧
      k + C_pot_split * q ≤ C_pot_split * e.tree.credit + pullCost + levelCost * h := by
  obtain ⟨pc,r,hl,slot,ne⟩ := e.rim ns
  obtain ⟨v,rd,root,item,test,gn⟩ := readRim_exec (side := side) (f := f) pc hl gp
  obtain ⟨b,w,ex,o,gl,gm,gk,nil⟩ := e.detach ns nd keys di dl df (root.trans gr) (item.trans slot)
  obtain ⟨u,run,ap⟩ := partPair_runs (e.parts o sort) gl gm gk nil
  have wide := Routine.seq_runs rGuard ((detachPiece side).sound rGuard ex).1 run
  have br := choose_no (i := reg6) (restore side) (by change v reg6 ≠ v rNull; rwa [test,gn]) wide
  have full := Routine.seq_runs rGuard ((readRim side).sound rGuard rd).1 br
  refine ⟨u,_,_,full.mono le_rfl ?_,ap,?_⟩
  · have az : (readRim side).allocs = 0 := by cases side <;> rfl
    have al : (detachPiece side).allocs = 0 := by cases side <;> rfl
    simp [Store.size,az,al,Finmap.keys_union,o.keys,keys]
  · have le := e.ctx.height_le
    have mh : min (if side then H else h) (if side then h else H) = h := by
      cases side <;> simp [min_eq_left (show h ≤ H by omega),min_eq_right (show h ≤ H by omega)]
    have cr : e.first.credit + e.second.credit ≤ e.tree.credit + 2 := by
      cases side
      · rw [Nat.add_comm]; exact e.credit
      · exact e.credit
    have bnd := Nat.mul_le_mul_left C_pot_split cr
    have rdCost : (readRim side).cost ≤ 20 := by cases side <;> decide
    have det : (detachPiece side).cost ≤ (detachPiece true).cost + (detachPiece false).cost := by
      cases side <;> omega
    rw [mh]
    unfold pullCost levelCost pairCost cutPairCost
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_zero] at bnd ⊢
    omega

theorem Edge.pull_runs (e : Edge side t h) (lt : h < H)
    (ns : t.NodesStored a t.rootAddr) (nd : t.allAddrs.Nodup)
    (keys : a.keys = t.allAddrs.toFinset) (di : DLLAt a t.allItemAddrs)
    (dl : ∀ i ≤ H, DLLAt a (t.levelAt i)) (df : a.Disjoint f)
    (sort : List.Pairwise (· < ·) (t.inOrder.map Item.key))
    (gr : g rRoot = .ptr t.rootAddr) (gp : g reg4 = .ptr e.sub.rootAddr) :
    ∃ u q k xs m ys, (pull side).Runs ⟨g,a ∪ f⟩ u k (a ∪ f).keys.card ∧
      Apart xs m ys q f u ∧ t.inOrder = xs ++ [m] ++ ys ∧
      (if side then ys else xs) = e.sub.inOrder ∧
      k + C_pot_split * q ≤ C_pot_split * t.credit + pullCost + levelCost * h := by
  rcases e.peel lt with ⟨b,eq,pc⟩ | ⟨w,eq,pc⟩
  · subst t
    rw [← pc] at gp ⊢
    obtain ⟨st,r,hl,slot,z⟩ := b.rim ns
    obtain ⟨v,rd,root,item,test,gn⟩ := readRim_exec (side := side) (f := f) st hl gp
    obtain ⟨u,q,k,run,ap,hw⟩ := b.restore_runs ns nd keys di dl df sort (root.trans gr) (item.trans slot)
    have br := choose_yes (i := reg6) (wideDetach side) (test.trans (z.trans gn.symm)) run
    have full := Routine.seq_runs rGuard ((readRim side).sound rGuard rd).1 br
    refine ⟨u,q,_,_,_,_,full.mono le_rfl ?_,ap,b.order,by cases side <;> rfl,?_⟩
    · have az : (readRim side).allocs = 0 := by cases side <;> rfl
      simp [az,Store.size]
    · have rdCost : (readRim side).cost ≤ 20 := by cases side <;> decide
      unfold pullCost levelCost
      simp only [Nat.add_mul]
      omega
  · subst t
    rw [← pc] at gp ⊢
    obtain ⟨u,q,k,run,ap,hw⟩ := w.pull_runs ns nd keys di dl df sort gr gp
    exact ⟨u,q,k,_,_,_,run,ap,w.inorder,by cases side <;> rfl,hw⟩
