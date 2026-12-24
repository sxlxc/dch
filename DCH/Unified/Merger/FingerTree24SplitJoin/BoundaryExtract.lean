module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Extract
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def boundaryExtract := Routine.seq rGuard boundaryRoutine extract

def extractCostBase := pullCost + levelCost + 35

/-- Find and physically detach the entire boundary subtree containing the
pivot. If there is a parent, the returned heaps own the two trees and the
single separating item. The input tree itself is returned at the root. -/
theorem boundaryExtract_runs {s : Store24} {p phi : ℕ} {a f : Rows}
    {pre suf : List Item} {m : Item}
    (hm : Tree24Model p (pre ++ m :: suf) phi a)
    (hh : s.heap = a ∪ f) (df : a.Disjoint f)
    (gr : s.reg rRoot = .ptr p) (gm : s.reg rItem = .ptr m.addr) :
    ∃ (t : Store24) (q w k : ℕ) (branch : NTree k),
      boundaryExtract.Runs s t w s.size ∧
      Extracted (pre ++ m :: suf) branch.inOrder q f t ∧ m ∈ branch.inOrder ∧
      k ≤ Nat.log 2 (min pre.length suf.length + 1) ∧
      w + C_pot_split * q ≤ C_pot_split * phi +
        extractCostBase * (1 + Nat.log 2 (min pre.length (m :: suf).length + 1)) := by
  obtain ⟨H,tree,rfl,ord,nd,sort,keys,ns,di,dl,rfl⟩ := hm
  obtain ⟨h,e,stored,bound⟩ := locate_host ord nd ns
  obtain ⟨row, hl, hp, _⟩ := stored
  let v := (s.put rNull .nil).put reg7 (s.reg rItem)
  let w := v.put reg4 (row parentField)
  have look : v.heap.lookup m.addr = some row := by
    change s.heap.lookup _ = _
    rw [hh]; exact lookup_union_owned hl
  have ex : boundaryInit.exec s = some w :=
    Step.exec_seq (Step.exec_clear _ s) (Step.exec_seq (Step.exec_copy _ _ _)
      (Step.exec_read rItem parentField reg4 (s := v) gm look))
  have hs : tree.NodesStored w.heap tree.rootAddr := by
    have he : w.heap = a ∪ f := hh
    rw [he]; exact ns.congr fun i _ row hl => ⟨row, lookup_union_owned hl, fun _ _ => rfl⟩
  have levels : ∀ i ≤ H, DLLAt w.heap (tree.levelAt i) := by
    intro i hi
    exact (dl i hi).congr fun _ _ row hl =>
      ⟨row, (by change s.heap.lookup _ = _; rw [hh]; exact lookup_union_owned hl), rfl, rfl⟩
  have cur : w.reg reg4 = .ptr e.sub.rootAddr := by rw [← hp]; rfl
  have go : w.reg reg7 ≠ w.reg rNull := by change s.reg rItem ≠ .nil; rw [gm]; simp
  obtain ⟨u,k,out,run,heap,reg,side,_,hi,root⟩ := boundaryLoop_keep e hs levels nd ord bound cur rfl go
  have first := Routine.seq_runs rGuard (boundaryInit.sound rGuard ex).1 run
  have eu : u = ⟨u.reg,a ∪ f⟩ := by
    have h : u.heap = a ∪ f := heap.trans hh
    rw [← h]
  obtain ⟨t,q,j,tail,post,cost⟩ := extract_runs out side ns nd keys di dl df
    (by rw [ord]; exact sort) (root.trans gr) reg
  rw [← eu] at tail
  rw [ord] at post
  have full := Routine.seq_runs rGuard first tail
  refine ⟨t,q,_,k,out.sub,full.mono le_rfl ?_,post,out.contains,hi,?_⟩
  · change max (max (s.size + 0) s.size) (a ∪ f).keys.card ≤ s.size
    simp [Store.size,hh]
  · have le : k ≤ Nat.log 2 (min pre.length (m :: suf).length + 1) :=
      hi.trans (Nat.log_mono_right (by simp))
    have step := Nat.mul_le_mul_left levelCost le
    have co : boundaryInit.cost = 5 := rfl
    rw [co,Nat.mul_add extractCostBase,Nat.mul_one,extractCostBase,Nat.add_mul,Nat.add_mul]
    omega
