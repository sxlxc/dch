module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Repair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- Empty-aware exact representation. The potential and storage of an empty tree are zero. -/
def Model (root : Word) (xs : List Item) (phi : ℕ) (a : Rows) : Prop :=
  (root = .nil ∧ xs = [] ∧ phi = 0 ∧ a = ∅) ∨
  ∃ p, root = .ptr p ∧ Tree24Model p xs phi a

theorem Model.card_le {root xs phi a} (h : Model root xs phi a) :
    a.keys.card ≤ 2 * xs.length := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, hm⟩
  · simp
  · exact hm.card_le

theorem Model.rep {root xs phi a} (h : Model root xs phi a) (ne : xs ≠ []) :
    ∃ p, root = .ptr p ∧ Tree24Rep p (xs.head ne).addr (xs.getLast ne).addr
      (xs.map fun it => (it.key, it.payload)) phi a := by
  rcases h with ⟨_, e, _⟩ | ⟨p, e, hm⟩
  · contradiction
  exact ⟨p, e, hm.toTree24Rep⟩

theorem edge_last {H : ℕ} (t : NTree H) :
    ∃ (e : Edge true t 0) (pre : List Item) (x : Item),
      e.sub.items = pre ++ [x] ∧ t.inOrder = e.ctx.leftInOrder ++ pre ++ [x] := by
  obtain ⟨⟨ctx, leaf⟩, hp, hi, hl⟩ := t.locateRightmost
  have ne : leaf.items ≠ [] := leaf.inOrder_nonempty
  have eq := List.dropLast_append_getLast ne
  refine ⟨⟨ctx, leaf, hp, hi, hl⟩, _, _, eq.symm, ?_⟩
  dsimp only at hp hi ⊢
  rw [List.append_assoc, eq, ← hp, ctx.plug_inOrder]
  simp [hi, NTree.inOrder]

theorem edge_first {H : ℕ} (t : NTree H) :
    ∃ (e : Edge false t 0) (x : Item) (ys : List Item),
      e.sub.items = x :: ys ∧ t.inOrder = x :: (ys ++ e.ctx.rightInOrder) := by
  obtain ⟨⟨ctx, leaf⟩, hp, hi, hl⟩ := t.locateLeftmost
  have ne : leaf.items ≠ [] := leaf.inOrder_nonempty
  obtain ⟨x, ys, eq⟩ := List.exists_cons_of_ne_nil ne
  refine ⟨⟨ctx, leaf, hp, hi, hl⟩, x, ys, eq, ?_⟩
  dsimp only at hp hi ⊢
  rw [← hp, ctx.plug_inOrder]
  simp [hi, NTree.inOrder, eq]

def popRoutine : Prog24 := Routine.seq rGuard (detachStep.toRoutine rGuard) repairLoopRoutine
def popCost := detachStep.cost + 4 * K_del + 3

theorem popRoutine_runs {root phi : ℕ} {xs : List Item} {m : Item} {a f : Rows} {s : Store24}
    (hm : Tree24Model root (xs ++ [m]) phi a) (hh : s.heap = a ∪ f) (hd : a.Disjoint f)
    (hr : s.reg rRoot = .ptr root) (hi : s.reg rItem = .ptr m.addr) :
    ∃ t b c host phi' k,
      popRoutine.Runs s t k s.size ∧ t.size ≤ s.size ∧ Saved s t ∧ t.reg rNull = .nil ∧
      t.heap = b ∪ (c ∪ f) ∧ b.Disjoint (c ∪ f) ∧ c.Disjoint f ∧
      c.keys = {m.addr} ∧ ItemStored c host m ∧ Model (t.reg rRoot) xs phi' b ∧
      k + K_del * phi' ≤ K_del * phi + popCost := by
  obtain ⟨H, tree, rfl, order, nd, sorted, keys, stored, dl, levels, rfl⟩ := hm
  obtain ⟨e, pre, x, leaf, ord⟩ := edge_last tree
  rw [order] at ord
  have eq : m = x := by simpa using congrArg List.getLast? ord
  subst x
  obtain ⟨u, c, ex, dc, kc, ic, post⟩ := detach_leaf_exec (sufI := []) (rIts := [])
    e.plug (by rw [List.append_nil]; exact leaf) (by rw [List.append_nil]; exact order)
    nd (by simpa using sorted) keys stored (by simpa [order] using dl) levels hh hd hr hi rfl
  rw [List.append_nil] at post
  obtain ⟨start, size⟩ := detachStep.sound rGuard ex
  have az : detachStep.allocs = 0 := rfl
  rw [az, Nat.add_zero] at start size
  have keep := saved_step (q := detachStep) (by decide) ex
  have cr : tree.credit = e.ctx.credit + e.sub.credit := by
    rw [← e.ctx.plug_credit, e.plug]
  rcases post with ⟨emp, hu, ru, nu, gu⟩ |
      ⟨b, p, q, _, hu, db, ru, nu, gu, hm', hq⟩ | ⟨b, inv, hq⟩
  · have stop : repairLoopRoutine.Runs u u 1 u.size := whileNeq_done (gu.trans nu.symm)
    have run := Routine.seq_runs rGuard start stop
    exact ⟨u, ∅, c, e.sub.addr, 0, _, run.mono le_rfl (by omega), size, keep, nu,
      by simpa using hu, Finmap.disjoint_empty _, dc, kc, ic, .inl ⟨ru, emp, rfl, rfl⟩, by simp [popCost]; omega⟩
  · have stop : repairLoopRoutine.Runs u u 1 u.size := whileNeq_done (gu.trans nu.symm)
    have run := Routine.seq_runs rGuard start stop
    refine ⟨u, b, c, _, q, _, run.mono le_rfl (by omega), size, keep, nu,
      hu, db, dc, kc, ic, .inr ⟨p, ru, hm'⟩, ?_⟩
    rw [← cr] at hq
    have bound := Nat.mul_le_mul_left K_del hq
    rw [Nat.mul_succ] at bound
    unfold popCost
    omega
  · obtain ⟨t, b', p, q, k, run, saved, sz, ht, db, rt, nt, model, cost⟩ :=
      repair_saved_runs _ rfl inv
    have full := Routine.seq_runs rGuard start run
    refine ⟨t, b', c, _, q, _, full.mono le_rfl (by omega), sz.trans size, keep.trans saved, nt,
      ht, db, dc, kc, ic, .inr ⟨p, rt, model⟩, ?_⟩
    rw [← cr] at hq
    have bound := Nat.mul_le_mul_left K_del hq
    unfold popCost
    omega
