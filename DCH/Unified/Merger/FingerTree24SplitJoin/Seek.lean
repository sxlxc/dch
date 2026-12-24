module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Boundary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- Ascend only while both horizontal neighbours exist. -/
def boundaryStep : Step R 10 :=
  .seq (.read reg4 prevField reg5) (.seq (.read reg4 nextField reg6)
    (.ifEq reg5 reg4 (.clear reg7)
      (.ifEq reg6 rNull (.clear reg7) (.read reg4 parentField reg4))))

def boundaryLoop := repeatWhileNeq reg7 rNull rGuard (boundaryStep.toRoutine rGuard)
def boundaryInit : Step R 10 :=
  Step.seqList [.clear rNull, .copy rItem reg7, .read rItem parentField reg4]
def boundaryRoutine := Routine.seq rGuard (boundaryInit.toRoutine rGuard) boundaryLoop

variable {H : ℕ} {t : NTree H} {m : Item} {pre suf : List Item} {a : Rows}

theorem boundaryLoop_keep {h : ℕ} (e : Focus t m h) {s : Store24}
    (hs : t.NodesStored s.heap t.rootAddr)
    (dl : ∀ i ≤ H, DLLAt s.heap (t.levelAt i)) (nd : t.allAddrs.Nodup)
    (ord : t.inOrder = pre ++ m :: suf)
    (lim : h ≤ Nat.log 2 (min pre.length suf.length + 1))
    (cur : s.reg reg4 = .ptr e.sub.rootAddr) (gn : s.reg rNull = .nil)
    (go : s.reg reg7 ≠ s.reg rNull) :
    ∃ (u : Store24) (k : ℕ) (out : Focus t m k),
      boundaryLoop.Runs s u (9 * (k-h+1) + 1) s.size ∧ u.heap = s.heap ∧
      u.reg reg4 = .ptr out.sub.rootAddr ∧ out.onSide ∧
      h ≤ k ∧ k ≤ Nat.log 2 (min pre.length suf.length + 1) ∧ u.reg rRoot = s.reg rRoot := by
  obtain ⟨row,hl,hp,left,right⟩ := e.row hs dl nd
  let v := s.put reg5 (row prevField)
  let w := v.put reg6 (row nextField)
  have hw : w.reg reg4 = .ptr e.sub.rootAddr := cur
  have hn : w.reg rNull = .nil := gn
  have hpr : w.reg reg5 = row prevField := rfl
  have hnx : w.reg reg6 = row nextField := rfl
  have l : w.reg reg5 = w.reg reg4 ↔ e.ctx.leftLevel h = [] := by rw [hw,hpr,left]
  have r : w.reg reg6 = w.reg rNull ↔ e.ctx.rightLevel h = [] := by rw [hn,hnx,right]
  have rd1 := Step.exec_read reg4 prevField reg5 (s := s) cur hl
  have rd2 := Step.exec_read reg4 nextField reg6 (s := v) cur hl
  by_cases side : e.onSide
  · let u := w.put reg7 .nil
    have ex : boundaryStep.exec s = some u := by
      refine Step.exec_seq rd1 (Step.exec_seq rd2 ?_)
      by_cases le : e.ctx.leftLevel h = []
      · exact Step.exec_ifEq_true (l.mpr le) rfl
      exact Step.exec_ifEq_false (mt l.mp le) (Step.exec_ifEq_true (r.mpr (side.resolve_left le)) rfl)
    have stop : u.reg reg7 = u.reg rNull := hn.symm
    have full := whileNeq_step (g := rGuard) go (boundaryStep.sound rGuard ex).1 (whileNeq_done stop)
    refine ⟨u,h,e,full.mono ?_ ?_,rfl,hw,side,le_rfl,lim,rfl⟩
    · change 7 + 2 + 1 ≤ _; omega
    · change max (max s.size (s.size + 0)) (max s.size s.size) ≤ _; omega
  · have nL : e.ctx.leftLevel h ≠ [] := fun z => side (.inl z)
    have nR : e.ctx.rightLevel h ≠ [] := fun z => side (.inr z)
    have lt := interior_bound e.plug e.contains ord nd nL nR
    obtain ⟨up, eq⟩ := e.parent side
    let u := w.put reg4 (row parentField)
    have ex : boundaryStep.exec s = some u :=
      Step.exec_seq rd1 (Step.exec_seq rd2 (Step.exec_ifEq_false (mt l.mp nL)
        (Step.exec_ifEq_false (mt r.mp nR) (Step.exec_read _ _ _ hw hl))))
    have nxt : u.reg reg4 = .ptr up.sub.rootAddr := by
      rw [eq, ← hp]; rfl
    obtain ⟨z,k,out,tail,heap,here,atEnd',lo,hi,keep⟩ :=
      boundaryLoop_keep up (s := u) hs dl nd ord lt nxt hn go
    have full := whileNeq_step go (boundaryStep.sound rGuard ex).1 tail
    refine ⟨z,k,out,full.mono ?_ ?_,heap,here,atEnd',by omega,hi,keep⟩
    · have cost : boundaryStep.cost = 7 := rfl
      rw [cost]; omega
    · change max (max s.size (s.size + 0)) (max s.size s.size) ≤ _; omega
termination_by Nat.log 2 (min pre.length suf.length + 1) - h
decreasing_by omega

theorem boundaryLoop_runs {h : ℕ} (e : Focus t m h) {s : Store24}
    (hs : t.NodesStored s.heap t.rootAddr)
    (dl : ∀ i ≤ H, DLLAt s.heap (t.levelAt i)) (nd : t.allAddrs.Nodup)
    (ord : t.inOrder = pre ++ m :: suf)
    (lim : h ≤ Nat.log 2 (min pre.length suf.length + 1))
    (cur : s.reg reg4 = .ptr e.sub.rootAddr) (gn : s.reg rNull = .nil)
    (go : s.reg reg7 ≠ s.reg rNull) :
    ∃ (u : Store24) (k : ℕ) (out : Focus t m k),
      boundaryLoop.Runs s u (9 * (k-h+1) + 1) s.size ∧ u.heap = s.heap ∧
      u.reg reg4 = .ptr out.sub.rootAddr ∧ out.onSide ∧
      h ≤ k ∧ k ≤ Nat.log 2 (min pre.length suf.length + 1) := by
  obtain ⟨u,k,out,run,heap,reg,side,lo,hi,_⟩ := boundaryLoop_keep e hs dl nd ord lim cur gn go
  exact ⟨u,k,out,run,heap,reg,side,lo,hi⟩

/-- The first extreme ancestor of the pivot host is reached in logarithmic
smaller-side work, even for a pivot stored above the bottom level. -/
theorem boundaryRoutine_runs {s : Store24} {p phi : ℕ} {f : Rows}
    (hm : Tree24Model p (pre ++ m :: suf) phi a)
    (hh : s.heap = a ∪ f) (gm : s.reg rItem = .ptr m.addr) :
    ∃ (u : Store24) (H k : ℕ) (tree : NTree H) (out : Focus tree m k),
      boundaryRoutine.Runs s u (16 + 9 * Nat.log 2 (min pre.length suf.length + 1)) s.size ∧
      u.heap = s.heap ∧ u.reg reg4 = .ptr out.sub.rootAddr ∧ out.onSide ∧
      k ≤ Nat.log 2 (min pre.length suf.length + 1) ∧
      tree.rootAddr = p ∧ tree.inOrder = pre ++ m :: suf ∧ tree.NodesStored a p ∧
      tree.allAddrs.Nodup ∧ tree.credit = phi := by
  obtain ⟨H,tree,rfl,ord,nd,_,_,ns,_,dl,rfl⟩ := hm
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
  have full := Routine.seq_runs rGuard (boundaryInit.sound rGuard ex).1 run
  refine ⟨u,H,k,tree,out,full.mono ?_ ?_,heap,reg,side,hi,rfl,ord,ns,nd,rfl⟩
  · have cost : boundaryInit.cost = 5 := rfl
    rw [cost]; omega
  · change max (s.size + 0) s.size ≤ _; omega
