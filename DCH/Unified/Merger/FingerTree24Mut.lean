module

public import DCH.Unified.Merger.FingerTree24Mut.Core
public import DCH.Unified.Merger.FingerTree24Mut.Insert
public import DCH.Unified.Merger.FingerTree24Mut.Delete
public import DCH.Unified.Merger.FingerTree24Mut.Search
import Mathlib.Tactic

/-! Umbrella module for the mutable node-oriented level-linked `(2,4)`-finger-tree
at uniform field width `F = 10` (Paper Theorem 20, Part 1):

- `FingerTree24Mut.Core`: 10-field physical schema (`Tree24Model`, `Tree24Rep`), direct bridges
  `Tree24Rep.toRep`, `Tree24Rep.toLevelsReclaimable`, `Tree24Rep.card_le` (`≤ 2 * xs.length`),
  `createSingletonRoutine_runs`, and reusable DLL splice/unlink-free routines.
- `FingerTree24Mut.Insert`: true `O(1)` amortized `insertAfterRoutine_runs` and
  `insertBeforeRoutine_runs` with real `.alloc` and framed heaps.
- `FingerTree24Mut.Delete`: true `O(1)` amortized `deleteItemRoutine_runs` with ZERO net
  allocations (`peak = s.size`), real hardware `.release` of the deleted item and every
  fused/collapsed node, and zero leaked rows (`t.heap = frame` when emptying the tree).
- `FingerTree24Mut.Search`: read-only `O(1 + log d)` worst-case `fingerSearchRoutine_runs`
  (`t.heap = s.heap`, `peak = s.size`, exact predecessor `predWord items x`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24Mut

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open DCH.Unified.Merger.FingerTree24
open scoped Classical

/-- Any `Tree24Model` immediately exposes `Tree24Rep` (hence `FingerTree24.Rep`,
`FingerTree24.LevelsReclaimable`, and `owned.keys.card ≤ 2 * items.length`). -/
theorem Tree24Model.toTree24Rep {root phi : ℕ} {items : List Item} {owned : Rows}
    (h : Tree24Model root items phi owned) :
    let hne : items ≠ [] := h.nonempty
    Tree24Rep root (items.head hne).addr (items.getLast hne).addr
      (items.map fun it => (it.key, it.payload)) phi owned := by
  intro hne
  exact ⟨items, rfl,
    by rw [List.head?_eq_some_head hne]; rfl,
    by rw [List.getLast?_eq_getLast_of_ne_nil hne]; rfl, h⟩

/-- `Tree24Rep`-level corollary for `insertAfterRoutine`: preserves `Tree24Rep` (and therefore
`FingerTree24.Rep` and `FingerTree24.LevelsReclaimable`) with exact `O(1)` amortized work. -/
theorem insertAfterRoutine_rep_runs (s : Store24) (owned frame : Rows)
    (root : ℕ) (preI sufI : List Item) (tgt : Item) (phi : ℕ) (k : ℝ) (pay : Word)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr root) (hregItem : s.reg rItem = .ptr tgt.addr)
    (hregKey : s.reg rKey = .scalar k) (hregPay : s.reg rPay = pay)
    (hmod : Tree24Model root (preI ++ [tgt] ++ sufI) phi owned)
    (hlt : tgt.key < k) (hnext : ∀ s0, sufI.head? = some s0 → k < s0.key) :
    ∃ t owned' root' newA leftEnd' rightEnd' phi' work,
      insertAfterRoutine.Runs s t work (t.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg rItem = .ptr newA ∧
      newA ∉ owned ∧
      Tree24Rep root' leftEnd' rightEnd'
        ((preI ++ [tgt, ⟨newA, k, pay⟩] ++ sufI).map fun it => (it.key, it.payload)) phi' owned' ∧
      work + C_pot_ins * phi' ≤ C_pot_ins * phi + C_ins_after ∧
      t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length + 2) := by
  obtain ⟨t, owned', root', newA, phi', work, hrun, hh, hd, hrR, hrI, hnotO, hmod', hw, hsz⟩ :=
    insertAfterRoutine_runs s owned frame root preI sufI tgt phi k pay
      hheap hdisj hregRoot hregItem hregKey hregPay hmod hlt hnext
  have hrep := hmod'.toTree24Rep
  exact ⟨t, owned', root', newA, _, _, phi', work, hrun, hh, hd, hrR, hrI, hnotO, hrep, hw, hsz⟩

/-- `Tree24Rep`-level corollary for `insertBeforeRoutine`: preserves `Tree24Rep` with exact
`O(1)` amortized work. -/
theorem insertBeforeRoutine_rep_runs (s : Store24) (owned frame : Rows)
    (root : ℕ) (preI sufI : List Item) (tgt : Item) (phi : ℕ) (k : ℝ) (pay : Word)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr root) (hregItem : s.reg rItem = .ptr tgt.addr)
    (hregKey : s.reg rKey = .scalar k) (hregPay : s.reg rPay = pay)
    (hmod : Tree24Model root (preI ++ [tgt] ++ sufI) phi owned)
    (hprev : ∀ p, preI.getLast? = some p → p.key < k) (hlt : k < tgt.key) :
    ∃ t owned' root' newA leftEnd' rightEnd' phi' work,
      insertBeforeRoutine.Runs s t work (t.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg rItem = .ptr newA ∧
      newA ∉ owned ∧
      Tree24Rep root' leftEnd' rightEnd'
        ((preI ++ [⟨newA, k, pay⟩, tgt] ++ sufI).map fun it => (it.key, it.payload)) phi' owned' ∧
      work + C_pot_ins * phi' ≤ C_pot_ins * phi + C_ins_before ∧
      t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length + 2) := by
  obtain ⟨t, owned', root', newA, phi', work, hrun, hh, hd, hrR, hrI, hnotO, hmod', hw, hsz⟩ :=
    insertBeforeRoutine_runs s owned frame root preI sufI tgt phi k pay
      hheap hdisj hregRoot hregItem hregKey hregPay hmod hprev hlt
  have hrep := hmod'.toTree24Rep
  exact ⟨t, owned', root', newA, _, _, phi', work, hrun, hh, hd, hrR, hrI, hnotO, hrep, hw, hsz⟩

/-- `Tree24Rep`-level corollary for `deleteItemRoutine`: either frees the entire tree cleanly
(`t.heap = frame`, `rRoot = .nil`) or preserves `Tree24Rep` with `peak = s.size`, real hardware
`.release`, and exact `O(1)` amortized work. -/
theorem deleteItemRoutine_rep_runs {root phi : ℕ} {preI sufI : List Item} {tgt : Item}
    {owned frame : Rows} {s : Store24}
    (hmod : Tree24Model root (preI ++ [tgt] ++ sufI) phi owned)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr root) (hregItem : s.reg rItem = .ptr tgt.addr) :
    ∃ t work,
      deleteItemRoutine.Runs s t work s.size ∧ t.size ≤ s.size ∧
      (preI ++ sufI = [] → t.heap = frame ∧ t.reg rRoot = .nil ∧ work ≤ C_del) ∧
      (preI ++ sufI ≠ [] → ∃ owned' root' leftEnd' rightEnd' phi',
        t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
        t.reg rRoot = .ptr root' ∧
        Tree24Rep root' leftEnd' rightEnd'
          ((preI ++ sufI).map fun it => (it.key, it.payload)) phi' owned' ∧
        work + C_pot_del * phi' ≤ C_pot_del * phi + C_del ∧
        t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length)) := by
  obtain ⟨t, work, hrun, hsz, hemp, hne⟩ :=
    deleteItemRoutine_runs hmod hheap hdisj hregRoot hregItem
  refine ⟨t, work, hrun, hsz, hemp, fun h => ?_⟩
  obtain ⟨owned', root', phi', hh, hd, hrR, hmod', hw, hszB⟩ := hne h
  exact ⟨owned', root', _, _, phi', hh, hd, hrR, hmod'.toTree24Rep, hw, hszB⟩

/-- `Tree24Rep`-level corollary for `fingerSearchRoutine`: read-only `O(1 + log d)` worst-case
finger search returning the exact predecessor pointer (or `.nil` if `x` precedes all keys). -/
theorem fingerSearchRoutine_rep_runs {root leftEnd rightEnd phi idx : ℕ}
    {xs : List (ℝ × Word)} {owned frame : Rows} {s : Store24} {x : ℝ}
    (hrep : Tree24Rep root leftEnd rightEnd xs phi owned)
    (hheap : s.heap = owned ∪ frame)
    (hidx : idx < xs.length)
    (hfinger : ∀ (items : List Item) (hmap : items.map (fun it => (it.key, it.payload)) = xs),
      Tree24Model root items phi owned →
      s.reg rItem = .ptr (items[idx]'(by have := congrArg List.length hmap; simp at this; omega)).addr)
    (hregKey : s.reg rKey = .scalar x) :
    ∃ (items : List Item) (fin : Fin R → Word) (work : ℕ),
      items.map (fun it => (it.key, it.payload)) = xs ∧
      Tree24Model root items phi owned ∧
      fingerSearchRoutine.Runs s ⟨fin, s.heap⟩ work s.size ∧
      fin rItem = predWord items x ∧
      work ≤ C_search * (1 + Nat.log 2 (Nat.dist idx (predIdx items x) + 1)) := by
  obtain ⟨items, hmap, _, _, hmod⟩ := hrep
  have hidxI : idx < items.length := by have := congrArg List.length hmap; simp at this; omega
  have hregI : s.reg rItem = .ptr (items[idx]'hidxI).addr := hfinger items hmap hmod
  obtain ⟨fin, work, hrun, hres, hw⟩ := fingerSearchRoutine_runs hmod hheap hidxI hregI hregKey
  exact ⟨items, fin, work, hmap, hmod, hrun, hres, hw⟩

end DCH.Unified.Merger.FingerTree24Mut
