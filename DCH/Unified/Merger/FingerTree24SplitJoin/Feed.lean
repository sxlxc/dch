module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Prepend
public import DCH.Unified.Merger.FingerTree24SplitJoin.Carry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

variable {A B : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a b f : Rows} {g : Reg}

def loadSpines : Step R 10 :=
  Step.seqList [.read reg21 parentField reg5, .read rPay parentField reg7,
    .copy rItem reg6, .copy rKey reg4, .copy rItem reg8]

def feedStep : Step R 10 := .seq (bridge reg21 rItem) loadSpines
def feedRoutine := Routine.seq rGuard (feedStep.toRoutine rGuard) carryRoutine

local macro "upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

theorem loadSpines_exec (j : Joining l m r 0 a f) (io : Handles r m g)
    (gl : g reg21 = optPtr l.allItemAddrs.getLast?) (root : g rRoot = .ptr l.rootAddr) :
    ∃ (g' : Reg) (L : Edge true l 0) (U : Edge false r 0),
      loadSpines.exec ⟨g, a ∪ f⟩ = some ⟨g', a ∪ f⟩ ∧
      Spines L U m g' ∧ g' reg8 ≠ g' rNull := by
  obtain ⟨L, pre, x, lx, ox⟩ := edge_last l
  obtain ⟨U, y, ys, ly, oy⟩ := edge_first r
  obtain ⟨rx, hx, px, _⟩ := (L.stored j.left).2.2 x (by rw [lx]; simp)
  obtain ⟨ry, hy, py, _⟩ := (U.stored j.right).2.2 y (by rw [ly]; simp)
  have gx : g reg21 = .ptr x.addr := by simpa [NTree.allItemAddrs, ox, optPtr] using gl
  have gy : g rPay = .ptr y.addr := by rw [io.gy, NTree.allItemAddrs, oy]; rfl
  let g1 := Function.update g reg5 (rx parentField)
  let g2 := Function.update g1 reg7 (ry parentField)
  let g3 := Function.update g2 reg6 (g2 rItem)
  let g4 := Function.update g3 reg4 (g3 rKey)
  let g5 := Function.update g4 reg8 (g4 rItem)
  have h1 := Step.exec_read reg21 parentField reg5 (s := ⟨g, a ∪ f⟩) gx (lookup_union_owned hx)
  have h2 := Step.exec_read rPay parentField reg7 (s := ⟨g1, a ∪ f⟩)
    (by dsimp only [g1]; upd; exact gy) (lookup_union_owned hy)
  have h3 := Step.exec_copy rItem reg6 (⟨g2, a ∪ f⟩ : Store24)
  have h4 := Step.exec_copy rKey reg4 (⟨g3, a ∪ f⟩ : Store24)
  have h5 := Step.exec_copy rItem reg8 (⟨g4, a ∪ f⟩ : Store24)
  refine ⟨g5, L, U, Step.exec_seq h1 (Step.exec_seq h2 (Step.exec_seq h3 (Step.exec_seq h4 h5))),
    ?_, ?_⟩
  · constructor <;> dsimp only [g5,g4,g3,g2,g1] <;> upd
    exact root
    exact io.gr
    exact io.gm
    exact io.gn
    exact px
    exact py
  · dsimp only [g5,g4,g3,g2,g1]; upd; rw [io.gm, io.gn]; simp




theorem feed_bridge (nd : l.allAddrs.Nodup) (keys : a.keys = l.allAddrs.toFinset)
    (nodes : l.NodesStored a l.rootAddr) (di : DLLAt a l.allItemAddrs)
    (dl : ∀ i ≤ A, DLLAt a (l.levelAt i)) (hd : Head r m b)
    (dab : a.Disjoint b) (df : (a ∪ b).Disjoint f)
    (io : Handles r m g) (gl : g reg21 = optPtr l.allItemAddrs.getLast?)
    (sort : List.Pairwise (· < ·) ((sequenceOf l m r).map Item.key)) :
    ∃ z, (bridge reg21 rItem).exec ⟨g,a ∪ b ∪ f⟩ = some ⟨g,z ∪ f⟩ ∧ Joining l m r 0 z f := by
  have ne : l.allItemAddrs ≠ [] := by simpa [NTree.allItemAddrs] using l.inOrder_nonempty
  have last := List.getLast?_eq_getLast_of_ne_nil ne
  rw [last] at gl
  have nn := union_nd keys hd.keys dab nd hd.nd
  have nr := (List.nodup_cons.mp hd.nd).2
  have d := (List.nodup_append.mp nn).2.2
  have ni : (l.allItemAddrs ++ m.addr :: r.allItemAddrs).Nodup :=
    List.nodup_append.mpr ⟨(List.nodup_append.mp nd).1,
      List.nodup_cons.mpr ⟨fun hx => (List.nodup_cons.mp hd.nd).1 (List.mem_append_left _ hx),
        (List.nodup_append.mp nr).1⟩,fun _ hx _ hy => d _ (List.mem_append_left _ hx) _
          (List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right fun h => List.mem_append_left _ h))⟩
  obtain ⟨z,ex,dz,ch,it⟩ := bridge_exec df gl io.gm last rfl ni (dll_left di) (dll_right dab hd.dll)
  refine ⟨z,ex,dz,ch.keys.trans ?_,?_,sort,
    nodes.congr (fun i _ => agreeStruct_trans (from_left _) (ch.structural i)),
    hd.node.congr (fun i _ => agreeStruct_trans (from_right dab _) (ch.structural i)),
    hd.mid.imp (fun _ h => h.congr (agreeStruct_trans (from_right dab _) (ch.structural _))),
    ?_,fun _ h => by omega,?_⟩
  · simpa [together] using union_keys keys hd.keys
  · simpa [together] using nn
  · simpa [sequenceOf,NTree.allItemAddrs] using it
  intro i _
  have hx := List.mem_of_getLast? last
  constructor
  · refine dllAt_of_lookup_eq_on (dll_left (b := b) (all_levels _ _ dl i)) fun x mx =>
      ch.other x (nodup_ne_of_mem_lr nd hx (node_mem mx)).symm
        (d _ (List.mem_append_right _ (node_mem mx)) _ (by simp))
  · refine dllAt_of_lookup_eq_on (dll_right dab (hd.levels i)) fun x mx =>
      ch.other x (d _ (List.mem_append_left _ hx) _ (List.mem_cons_of_mem _ (List.mem_append_right _ (node_mem mx)))).symm
        (fun e => (List.nodup_cons.mp hd.nd).1 (e ▸ List.mem_append_right _ (node_mem mx)))

theorem feedRoutine_runs {p q : ℕ} {xs : List Item}
    (hm : Tree24Model p xs q a) (hd : Head r m b)
    (dab : a.Disjoint b) (df : (a ∪ b).Disjoint f)
    (io : Handles r m g) (gl : g reg21 = optPtr (xs.map Item.addr).getLast?)
    (root : g rRoot = .ptr p)
    (sort : List.Pairwise (· < ·) ((xs ++ m :: r.inOrder).map Item.key)) :
    ∃ t z root' phi work, feedRoutine.Runs ⟨g,a ∪ b ∪ f⟩ t work (t.size+1) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ t.reg rRoot = .ptr root' ∧
      Tree24Model root' (xs ++ m :: r.inOrder) phi z ∧
      work + K_split * phi ≤ K_split * (q + r.credit) +
        (feedStep.cost + 1 + carryCost (Nat.log 2 (min xs.length r.inOrder.length + 1))) := by
  obtain ⟨A,l,rfl,rfl,nd,_,keys,ns,di,dl,rfl⟩ := hm
  have eq : sequenceOf l m r = l.inOrder ++ m :: r.inOrder := by simp [sequenceOf]
  obtain ⟨c,br,j⟩ := feed_bridge nd keys ns di dl hd dab df io gl (by rw [eq]; exact sort)
  obtain ⟨u,L,U,ld,sp,go⟩ := loadSpines_exec j io gl root
  have st := (feedStep.sound rGuard (Step.exec_seq br ld)).1
  obtain ⟨t,z,rt,phi,k,run,ht,dz,gt,mt,cost,sz⟩ := carryRoutine_runs L U j sp go
  have full := Routine.seq_runs rGuard st run
  rw [eq] at mt
  refine ⟨t,z,rt,phi,_,full.mono le_rfl ?_,ht,dz,gt,mt,?_⟩
  · have key : c.keys = (a ∪ b).keys := by rw [j.keys,union_keys keys hd.keys]; simp [together]
    have az : feedStep.allocs = 0 := rfl
    simp only [Store.size,az,Finmap.keys_union,key] at sz ⊢
    omega
  · have le : min A B ≤ Nat.log 2 (min l.inOrder.length r.inOrder.length + 1) := by
      apply Nat.le_log_of_pow_le (by decide)
      have := l.inOrder_length_ge; have := r.inOrder_length_ge
      have := Nat.pow_le_pow_right (n := 2) (by decide) (min_le_left A B)
      have := Nat.pow_le_pow_right (n := 2) (by decide) (min_le_right A B)
      rw [pow_succ] at *; omega
    have mono := Nat.mul_le_mul_left (climbStep.cost + 2) (Nat.succ_le_succ le)
    simp only [Nat.succ_eq_add_one] at mono
    unfold carryCost climbCost at cost ⊢
    omega
