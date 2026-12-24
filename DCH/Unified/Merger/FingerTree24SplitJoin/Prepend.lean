module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Head
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


local macro "upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

def prependStep : Step R 10 :=
  Step.seqList [.copy rKey rRoot, .copy rItem reg4, .read rPay parentField reg5,
    .copy rItem reg15, .read reg5 item0Field reg16, .read reg5 item1Field reg17,
    .read reg5 item2Field reg18]

def prependRoutine := Routine.seq rGuard (prependStep.toRoutine rGuard) bottomCommitAndSplitRoutine

structure Handles {H : ℕ} (r : NTree H) (m : Item) (g : Reg) : Prop where
  gm : g rItem = .ptr m.addr
  gr : g rKey = .ptr r.rootAddr
  gy : g rPay = optPtr r.allItemAddrs.head?
  gn : g rNull = .nil

theorem prepend_exec {H : ℕ} {r : NTree H} {m : Item} {a f : Rows} {g : Reg}
    (hd : Head r m a) (df : a.Disjoint f) (io : Handles r m g)
    (sort : List.Pairwise (· < ·) ((m :: r.inOrder).map Item.key)) :
    ∃ (u : Store24) (e : Edge false r 0),
      prependStep.exec ⟨g, a ∪ f⟩ = some u ∧
      BottomInsertReady e.ctx e.sub [] e.sub.items m (m :: r.inOrder) a u f := by
  obtain ⟨e, y, ys, eq, ord⟩ := edge_first r
  obtain ⟨ry, hy, py, _⟩ := hd.firstStored e eq
  obtain ⟨⟨rl, hl, _, _, _, _, _, i0, i1, i2⟩, _⟩ := (e.stored hd.node).2
  have gy : g rPay = .ptr y.addr := by rw [io.gy, NTree.allItemAddrs, ord]; rfl
  let g1 := Function.update g rRoot (g rKey)
  let g2 := Function.update g1 reg4 (g1 rItem)
  let g3 := Function.update g2 reg5 (ry parentField)
  let g4 := Function.update g3 reg15 (g3 rItem)
  let g5 := Function.update g4 reg16 (rl item0Field)
  let g6 := Function.update g5 reg17 (rl item1Field)
  let g7 := Function.update g6 reg18 (rl item2Field)
  have h1 := Step.exec_copy rKey rRoot (⟨g, a ∪ f⟩ : Store24)
  have h2 := Step.exec_copy rItem reg4 (⟨g1, a ∪ f⟩ : Store24)
  have h3 := Step.exec_read rPay parentField reg5 (s := ⟨g2, a ∪ f⟩)
    (by dsimp only [g2, g1]; upd; exact gy) (lookup_union_owned hy)
  have h4 := Step.exec_copy rItem reg15 (⟨g3, a ∪ f⟩ : Store24)
  have h5 := Step.exec_read reg5 item0Field reg16 (s := ⟨g4, a ∪ f⟩)
    (by dsimp only [g4, g3]; upd; exact py) (lookup_union_owned hl)
  have h6 := Step.exec_read reg5 item1Field reg17 (s := ⟨g5, a ∪ f⟩)
    (by dsimp only [g5, g4, g3]; upd; exact py) (lookup_union_owned hl)
  have h7 := Step.exec_read reg5 item2Field reg18 (s := ⟨g6, a ∪ f⟩)
    (by dsimp only [g6, g5, g4, g3]; upd; exact py) (lookup_union_owned hl)
  have ex : prependStep.exec ⟨g, a ∪ f⟩ = some ⟨g7, a ∪ f⟩ :=
    Step.exec_seq h1 (Step.exec_seq h2 (Step.exec_seq h3 (Step.exec_seq h4
      (Step.exec_seq h5 (Step.exec_seq h6 h7)))))
  have z : e.ctx.leftInOrder = [] := e.outside
  have order := e.ctx.plug_inOrder e.sub
  rw [e.plug, z, List.nil_append, NTree.inOrder] at order
  have root : e.ctx.rootOf e.sub.addr = r.rootAddr :=
    (e.ctx.plug_rootAddr e.sub).symm.trans (congrArg NTree.rootAddr e.plug)
  obtain ⟨_, rm, hm, _, c0, c1, c2, c3, k, k', pay⟩ := hd.mid
  refine ⟨_, e, ex, rfl, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, sort, ?_,
    ?_, ⟨rm, hm, c0, c1, c2, c3, k, k', pay⟩, hd.dll, ?_⟩
  · dsimp only [g7,g6,g5,g4,g3,g2,g1]; upd
    rw [io.gr, root]
  · dsimp only [g7,g6,g5,g4,g3,g2,g1]; upd; exact io.gn
  · dsimp only [g7,g6,g5,g4,g3,g2,g1]; upd; exact io.gm
  · dsimp only [g7,g6,g5,g4,g3]; upd; exact py
  · dsimp only [g7,g6,g5,g4,g3,g2,g1]; upd; exact io.gm
  · dsimp only [g7,g6,g5]; upd; exact i0
  · dsimp only [g7,g6]; upd; exact i1
  · dsimp only [g7]; upd; exact i2
  · rw [z, order]; rfl
  · rw [e.plug]; exact (List.nodup_cons.mp hd.nd).1
  · rw [e.plug]; exact (List.nodup_cons.mp hd.nd).2
  · rw [e.plug, hd.keys, List.toFinset_cons]
  · rw [root, e.plug]; exact hd.node
  · rw [e.plug]; exact fun i _ => hd.levels i

def prependCost := prependStep.cost + commitBottomStep.cost + 3 * K_split + 7

theorem prependRoutine_runs {H : ℕ} {r : NTree H} {m : Item} {a f : Rows} {g : Reg}
    (hd : Head r m a) (df : a.Disjoint f) (io : Handles r m g)
    (sort : List.Pairwise (· < ·) ((m :: r.inOrder).map Item.key)) :
    ∃ t b p q k, prependRoutine.Runs ⟨g, a ∪ f⟩ t k (t.size + 1) ∧
      t.heap = b ∪ f ∧ b.Disjoint f ∧ t.reg rRoot = .ptr p ∧
      Tree24Model p (m :: r.inOrder) q b ∧
      k + K_split * q ≤ K_split * r.credit + prependCost := by
  obtain ⟨u, e, ex, rd⟩ := prepend_exec hd df io sort
  obtain ⟨t, b, p, q, k, run, hh, db, rp, _, hm, hw, _, sz⟩ := bottomCommitAndSplitRoutine_runs rd
  rw [e.plug] at hw
  have full := Routine.seq_runs rGuard (prependStep.sound rGuard ex).1 run
  refine ⟨t, b, p, q, _, full.mono le_rfl ?_, hh, db, rp, hm, ?_⟩
  · have az : prependStep.allocs = 0 := rfl
    simp only [Store.size, hh, rows_union_card df, rows_union_card db, az]
    omega
  · unfold prependCost; omega
