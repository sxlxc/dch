module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Partition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- Two independently valid trees and the original separator cell. -/
structure Apart (xs : List Item) (m : Item) (ys : List Item) (phi : ℕ) (f : Rows) (s : Store24) : Prop where
  parts : ∃ a b c : Rows, ∃ l r p q host,
    s.heap = c ∪ (b ∪ (a ∪ f)) ∧ c.Disjoint (b ∪ (a ∪ f)) ∧ b.Disjoint (a ∪ f) ∧ a.Disjoint f ∧
    Tree24Model l xs p a ∧ Tree24Model r ys q b ∧ c.keys = {m.addr} ∧ ItemStored c host m ∧
    s.reg rRoot = .ptr l ∧ s.reg rKey = .ptr r ∧ p + q = phi
  item : s.reg rItem = .ptr m.addr
  pay : s.reg rPay = optPtr (ys.map Item.addr).head?
  nil : s.reg rNull = .nil
  prev : s.reg reg21 = optPtr (xs.map Item.addr).getLast?

def reorder (side : Bool) : Step R 10 :=
  if side then .skip else Step.seqList [.copy rRoot reg5,.copy rKey rRoot,.copy reg5 rKey]

def restore (side : Bool) := Routine.seq rGuard (dropChild side)
  (Routine.seq rGuard repairLoopRoutine ((reorder side).toRoutine rGuard))

theorem swapFrame {a b f : Rows} (da : a.Disjoint (b ∪ f)) (db : b.Disjoint f) :
    a ∪ (b ∪ f) = b ∪ (a ∪ f) ∧ b.Disjoint (a ∪ f) ∧ a.Disjoint f := by
  obtain ⟨h,i⟩ := (Finmap.disjoint_union_right ..).mp da
  exact ⟨by rw [← Finmap.union_assoc,Finmap.union_comm_of_disjoint h,Finmap.union_assoc],
    (Finmap.disjoint_union_right ..).mpr ⟨Finmap.Disjoint.symm _ _ h,db⟩,i⟩

namespace BinaryEdge
variable {h H : ℕ} {side : Bool} {g : Reg} {a b c f : Rows} (e : BinaryEdge side h H)

theorem restore_runs (ns : e.tree.NodesStored a e.tree.rootAddr) (nd : e.tree.allAddrs.Nodup)
    (keys : a.keys = e.tree.allAddrs.toFinset) (di : DLLAt a e.tree.allItemAddrs)
    (dl : ∀ i ≤ H, DLLAt a (e.tree.levelAt i)) (df : a.Disjoint f)
    (sort : List.Pairwise (· < ·) (e.tree.inOrder.map Item.key))
    (gr : g rRoot = .ptr e.tree.rootAddr) (gm : g rItem = .ptr e.sep.addr) :
    ∃ t q k, (restore side).Runs ⟨g,a ∪ f⟩ t k (a ∪ f).keys.card ∧
      Apart e.beforeItems e.sep e.afterItems q f t ∧
      k + C_pot_split * q ≤ C_pot_split * e.tree.credit + 24 * (h+1) + 70 + 3*C_pot_split := by
  obtain ⟨b,u,first,post,ld⟩ := e.drop ns nd keys di dl df gr gm
  obtain ⟨r,p,c,inv,dp,dc,mp,kc,ic⟩ := e.partition post ld nd sort
  obtain ⟨t,z,root,q,w,run,save,sz,ht,dz,rt,gn,mz,hw⟩ := repair_saved_runs _ rfl inv
  obtain ⟨ep,cp,pf⟩ := swapFrame dp dc
  rw [ep] at ht dz
  obtain ⟨ez,cz,zp⟩ := swapFrame dz cp
  rw [ez] at ht
  have key := save.key.trans ld.piece
  obtain ⟨v,step,ap⟩ : ∃ v, (reorder side).exec t = some v ∧
      Apart e.beforeItems e.sep e.afterItems (q+e.piece.credit) f v := by
    cases side
    · exact ⟨_,rfl,⟨p,z,c,e.piece.rootAddr,root,e.piece.credit,q,e.host,ht,cz,zp,pf,mp,mz,kc,ic,
        key,rt,Nat.add_comm ..⟩,save.item.trans ld.item,save.pay.trans ld.pay,gn,save.prev.trans ld.prev⟩
    · obtain ⟨eq,pz,zf⟩ := swapFrame zp pf
      rw [eq] at ht cz
      exact ⟨_,rfl,⟨z,p,c,root,e.piece.rootAddr,q,e.piece.credit,e.host,ht,cz,pz,zf,mz,mp,kc,ic,
        rt,key,rfl⟩,save.item.trans ld.item,save.pay.trans ld.pay,gn,save.prev.trans ld.prev⟩
  have full := Routine.seq_runs rGuard first (Routine.seq_runs rGuard run ((reorder side).sound rGuard step).1)
  refine ⟨v,_,_,full.mono le_rfl ?_,ap,?_⟩
  · have az : (reorder side).allocs = 0 := by cases side <;> rfl
    have := first.output_size
    rw [az]; omega
  · have lim : (reorder side).cost ≤ 5 := by cases side <;> decide
    have le : w ≤ K_split * w := Nat.le_mul_of_pos_left _ (by unfold K_split; omega)
    have sc := Nat.mul_le_mul_left K_split hw
    rw [e.credit]
    unfold C_pot_split C_pot_join
    nlinarith

end BinaryEdge
