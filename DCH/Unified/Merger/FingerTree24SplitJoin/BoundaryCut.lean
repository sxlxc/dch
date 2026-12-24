module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Isolate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def boundaryCutRoutine := Routine.seq rGuard boundaryRoutine isolateRoutine

/-- For any pivot, including an internal item, search from its host and
sever the boundary subtree's horizontal node links. No allocation is
needed. The parent pointer is retained for the subsequent removal. -/
theorem boundaryCutRoutine_runs {s : Store24} {p phi : ℕ} {a f : Rows}
    {pre suf : List Item} {m : Item}
    (hm : Tree24Model p (pre ++ m :: suf) phi a)
    (hh : s.heap = a ∪ f) (df : a.Disjoint f) (gm : s.reg rItem = .ptr m.addr) :
    ∃ (t : Store24) (b : Rows) (H k : ℕ) (tree : NTree H) (out : Focus tree m k),
      boundaryCutRoutine.Runs s t
        (50 + 33 * Nat.log 2 (min pre.length (m :: suf).length + 1)) s.size ∧
      t.heap = b ∪ f ∧ t.size = s.size ∧ t.reg reg4 = .ptr out.sub.rootAddr ∧
      out.onSide ∧ k ≤ Nat.log 2 (min pre.length suf.length + 1) ∧
      tree.rootAddr = p ∧ tree.inOrder = pre ++ m :: suf ∧
      tree.allAddrs.Nodup ∧ b.keys = tree.allAddrs.toFinset ∧ tree.credit = phi ∧
      Isolated out a b f := by
  obtain ⟨H,tree,rfl,ord,nd,_,keys,ns,di,dl,rfl⟩ := hm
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
  obtain ⟨u,k,out,run,heap,reg,side,_,hi⟩ := boundaryLoop_runs e hs levels nd ord bound cur rfl go
  have first := Routine.seq_runs rGuard (boundaryInit.sound rGuard ex).1 run
  have eu : u = ⟨u.reg,a ∪ f⟩ := by
    have h : u.heap = a ∪ f := heap.trans hh
    rw [← h]
  obtain ⟨b,g',tail,post,last,_,_⟩ := isolateRoutine_runs out side df ns nd dl di reg
  rw [← eu] at tail
  have full := Routine.seq_runs rGuard first tail
  refine ⟨_,b,H,k,tree,out,full.mono ?_ ?_,rfl,?_,last,side,hi,rfl,ord,nd,
    post.keys.trans keys,rfl,post⟩
  · have le : Nat.log 2 (min pre.length suf.length + 1) ≤
        Nat.log 2 (min pre.length (m :: suf).length + 1) := Nat.log_mono_right (by simp)
    have co : boundaryInit.cost = 5 := rfl
    rw [co]; omega
  · change max (max (s.size + 0) s.size) (a ∪ f).keys.card ≤ s.size
    simp [Store.size,hh]
  · simp [Store.size,hh,Finmap.keys_union,post.keys]
