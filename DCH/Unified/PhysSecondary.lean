module

public import DCH.Unified.Barrier
public import DCH.Hull.ChartProtection
public import DCH.Hull.ChartBootstrap
public import DCH.Hull.SingleChart
import Mathlib.Tactic

/-! Uniform polymorphic physical secondary-heap contract (`PhysSecondary`) at
field width `F = 12` (`= 10` data fields + `2` Arena links, with `4`-field query
projection in fields `0..3`), plus the 1-instruction `derefIndex` query adapter
so BOTH Round 1 (`baseHeap`) and Round 2 (`firstIndex`) share the exact same
bridge-header layout and interval-tree implementation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified
open PointerMachine HeapFrame Parametric Primal.Physical ChartIndex
open Merger.Physical.BridgeCode (Script Atom)
open VerticalFold (SmallReply smallPort)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open scoped Classical

/-- Dereference field `0` of a bridge header pointer before invoking a 4-field
query routine `P : Routine (3 + K) 4`. Mirrors `ChartIndex.follow` (which loads
field `1`) and `ChartMutableIndex.treeQuery` (which loads field `0`). -/
def derefCode {K : ℕ} (P : Routine (3 + K) 4) : Routine (3 + K) 4 :=
  let r := smallPort K 0
  .seq r ((Merger.Physical.BridgeCode.load (F := 4) r 0 r).code r) P

private theorem derefCode_runs {K : ℕ} {P : Routine (3 + K) 4} {s u : Store (3 + K) 4}
    {a : ℕ} {row : Fin 4 → Word} {time space : ℕ}
    (ptr : s.reg (smallPort K 0) = .ptr a) (rd : s.heap.lookup a = some row)
    (go : P.Runs (s.put (smallPort K 0) (row 0)) u time (s.size + space)) :
    (derefCode P).Runs s u (time + 2) (s.size + space) := by
  let r := smallPort K 0
  have ev : (Merger.Physical.BridgeCode.load (F := 4) r 0 r).exec s =
      some (s.put r (row 0)) := by
    simp [Merger.Physical.BridgeCode.load, Script.exec, Atom.exec, ptr, rd, r]
  have step1 := ((Merger.Physical.BridgeCode.load (F := 4) r 0 r).sound r ev).1
  exact (Routine.seq_runs r step1 go).mono (by change 1 + 1 + time ≤ _; omega)
    (max_le (Nat.le_add_right ..) le_rfl)

/-- Uniform bridge-header query adapter: wraps ANY `Index hp` so that the node
points to a stable header `a` whose field `0` holds the underlying query root.
This lets Round 1 (`baseHeap`) and Round 2 (`firstIndex`) share the exact same
directory-node layout. -/
def derefIndex {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D}
    (X : ChartIndex.Index hp) : ChartIndex.Index hp where
  kv := X.kv
  kc := X.kc
  vertical := derefCode X.vertical
  contact := derefCode X.contact
  price := X.price + 2
  positive := X.positive
  At h w a B := ∃ (aPtr : ℕ) (row : Fin 4 → Word),
    w = .ptr aPtr ∧ h.lookup aPtr = some row ∧ X.At h (row 0) a B
  mono := by
    rintro h k w a B ⟨aPtr, row, rfl, rd, ok⟩ keep
    exact ⟨aPtr, row, rfl, keep _ _ rd, X.mono ok keep⟩
  vertical_runs := by
    rintro a B n s q valid ⟨aPtr, row, ptr, rd, ok⟩ num den
    have h1 : (s.put (smallPort X.kv 0) (row 0)).reg (smallPort X.kv 0) = row 0 := by
      simp [Store.put]
    have h2 : (s.put (smallPort X.kv 0) (row 0)).reg (smallPort X.kv 1) = .scalar q.num := by
      simp only [Store.put]; rw [Function.update_of_ne]; exact num
      intro h; have := congrArg Fin.val h; simp [smallPort] at this
    have h3 : (s.put (smallPort X.kv 0) (row 0)).reg (smallPort X.kv 2) = .scalar q.den := by
      simp only [Store.put]; rw [Function.update_of_ne]; exact den
      intro h; have := congrArg Fin.val h; simp [smallPort] at this
    obtain ⟨u, ans, go, heap, rep, dir⟩ :=
      X.vertical_runs (s.put (smallPort X.kv 0) (row 0)) q valid (h1.symm ▸ ok) h2 h3
    have pos : 1 ≤ logBudget n := Nat.le_add_right 1 _
    have ht : X.price * logBudget n + 2 ≤ (X.price + 2) * logBudget n := by nlinarith
    have hs : s.size + X.price * logBudget n ≤ s.size + (X.price + 2) * logBudget n := by nlinarith
    exact ⟨u, ans, (derefCode_runs ptr rd go).mono ht hs, heap, rep, dir⟩
  contact_runs := by
    rintro a B n s q valid ⟨aPtr, row, ptr, rd, ok⟩ x y
    have h1 : (s.put (smallPort X.kc 0) (row 0)).reg (smallPort X.kc 0) = row 0 := by
      simp [Store.put]
    have h2 : (s.put (smallPort X.kc 0) (row 0)).reg (smallPort X.kc 1) = .scalar q.1 := by
      simp only [Store.put]; rw [Function.update_of_ne]; exact x
      intro h; have := congrArg Fin.val h; simp [smallPort] at this
    have h3 : (s.put (smallPort X.kc 0) (row 0)).reg (smallPort X.kc 2) = .scalar q.2 := by
      simp only [Store.put]; rw [Function.update_of_ne]; exact y
      intro h; have := congrArg Fin.val h; simp [smallPort] at this
    obtain ⟨u, go, heap, rep⟩ :=
      X.contact_runs (s.put (smallPort X.kc 0) (row 0)) q valid (h1.symm ▸ ok) h2 h3
    have ht : X.price * ((hp.contact a q).time + 1) + 2 ≤
        (X.price + 2) * ((hp.contact a q).time + 1) := by nlinarith
    have go' : X.contact.Runs (s.put (smallPort X.kc 0) (row 0)) u
        (X.price * ((hp.contact a q).time + 1)) (s.size + 0) := by
      simpa [Store.size, Store.put] using go
    exact ⟨u, (derefCode_runs ptr rd go').mono ht (by omega), heap, rep⟩

/-- Opacity condition on the bridge header row `a` so 4-field directory searches
never confuse `a` with a directory fork/tip. -/
def HeaderSafe (owned : Rows 12) (a : ℕ) : Prop :=
  ∃ row, owned.lookup a = some row ∧
    (∀ v, row 0 ≠ .scalar v) ∧
    (∀ v, row 1 ≠ .scalar v) ∧
    (row 0 = .nil → row 2 = .nil) ∧
    (∀ i, row 0 = .ptr i → i ∈ owned.keys) ∧
    ChartIndex.Closed (Barrier.projectN 8 owned) (row 0)

/-- Polymorphic physical secondary-heap interface at `F = 12` (`10` data fields +
`2` arena fields, 4-field query view in `0..3`). Instantiated by `baseHeap` for
Round 1 and by the output of our single Bootstrap Functor for Round 2. -/
structure PhysSecondary {V : Type} {D : ℕ → ℕ} (hp : Parametric.Heap V D)
    (X : ChartIndex.Index hp) where
  regs : ℕ
  hregs : 9 ≤ regs
  create : Routine regs 12
  insert : Routine regs 12
  delete : Routine regs 12
  clear : Routine regs 12
  State : Type
  emptyState : State
  model : State → V
  points : State → Finset Point
  history : State → ℕ
  credit : State → ℕ
  spaceC : ℕ
  rate : ℕ
  clearC : ℕ
  /-- Representation of a resident secondary attached to directory node `r` via
  bridge header `a`, owning exact 12-field subheap `owned` (`a ∈ owned`, `r ∉ owned`).
  Preserves outer fields `a[3]` (extent), `a[5]` (nav arena), `a[10..11]` (outer arena). -/
  At : Rows 12 → ℕ → ℕ → State → Rows 12 → Prop
  empty_spec : model emptyState = hp.empty ∧ points emptyState = ∅ ∧
    history emptyState = 0 ∧ credit emptyState = 0
  empty_keys : ∀ {h r a owned}, At h r a emptyState owned → owned.keys = {a}
  abstract_rep : ∀ {h r a st owned}, At h r a st owned →
    hp.rep (model st) (points st) (history st)
  header_mem : ∀ {h r a st owned}, At h r a st owned →
    a ∈ owned.keys ∧ r ∉ owned.keys ∧
    (∃ rRow, h.lookup r = some rRow ∧ rRow 1 = .ptr a ∧ rRow 2 = .ptr a) ∧
    (∃ aRow, owned.lookup a = some aRow ∧ aRow 4 = .scalar (history st) ∧
      X.At (Barrier.projectN 8 owned) (aRow 0) (model st) (points st))
  header_safe : ∀ {h r a st owned}, At h r a st owned → HeaderSafe owned a
  /-- Pointer closure across fields `0..9` (excluding outer-owned `a[3]` and `a[5]`),
  used for `Barrier.widen_framed` and `ChartIndex.Closed` in Round 2. -/
  closed_ptrs : ∀ {h r a st owned}, At h r a st owned →
    ∀ i row, owned.lookup i = some row →
      ∀ f : Fin 10, (i = a → f ≠ 3 ∧ f ≠ 5) →
        ∀ addr, row (Fin.castAdd 2 f) = .ptr addr → addr ∈ owned.keys ∧ addr ≠ a
  /-- Congruence when the ambient heap or outer-owned fields `a[3], a[5], a[10], a[11]` change. -/
  at_congr : ∀ {h h' r a st owned owned'},
    At h r a st owned →
    (∃ rRow, h'.lookup r = some rRow ∧ rRow 1 = .ptr a ∧ rRow 2 = .ptr a) →
    (∀ i, i ≠ a → owned'.lookup i = owned.lookup i) →
    (∀ oldA, owned.lookup a = some oldA →
      ∃ newA, owned'.lookup a = some newA ∧
        ∀ f : Fin 12, f ≠ 3 → f ≠ 5 → f ≠ 10 → f ≠ 11 → newA f = oldA f) →
    At h' r a st owned'
  live_space : ∀ {h r a st owned}, At h r a st owned →
    owned.keys.card ≤ spaceC * (1 + history st)
  /-- Allocate and attach an empty bridge header `a` to directory node `r` (`reg 0 = ptr r`). -/
  create_runs : ∀ (s : Store regs 12) (frame : Rows 12) (r : ℕ) (rRow : Fin 12 → Word),
    s.heap = frame →
    frame.lookup r = some rRow →
    s.reg ⟨0, by omega⟩ = .ptr r →
    ∃ t a owned work,
      create.Runs s t work (spaceC + frame.keys.card) ∧
      t.heap = owned ∪ (frame.insert r (Function.update (Function.update rRow 1 (.ptr a)) 2 (.ptr a))) ∧
      owned.Disjoint frame ∧
      At t.heap r a emptyState owned ∧
      (∃ aRow, owned.lookup a = some aRow ∧
        aRow 3 = .nil ∧ aRow 5 = .nil ∧ aRow 10 = .nil ∧ aRow 11 = .nil) ∧
      t.reg ⟨0, by omega⟩ = .ptr r ∧
      work ≤ rate
  /-- Insert fresh `p ∉ points st` into resident at node `r` (`reg 0 = ptr r`, `reg 1/2 = p`). -/
  insert_runs : ∀ (s : Store regs 12) (owned frame : Rows 12) (r a : ℕ) (st : State) (p : Point),
    s.heap = owned ∪ frame → owned.Disjoint frame →
    At s.heap r a st owned →
    p ∉ points st →
    s.reg ⟨0, by omega⟩ = .ptr r →
    s.reg ⟨1, by omega⟩ = .scalar p.1 →
    s.reg ⟨2, by omega⟩ = .scalar p.2 →
    ∃ t owned' st' work,
      insert.Runs s t work (spaceC * (1 + history st + 1) + frame.keys.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      At t.heap r a st' owned' ∧
      model st' = (hp.insert (model st) p).ret ∧
      points st' = Insert.insert p (points st) ∧
      history st' = history st + 1 ∧
      (∀ oldA newA, owned.lookup a = some oldA → owned'.lookup a = some newA →
        newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11) ∧
      work + credit st' ≤ credit st + rate * logBudget (history st + 1)
  /-- Delete live `p ∈ points st` from resident at node `r` (`reg 0 = ptr r`, `reg 1/2 = p`). -/
  delete_runs : ∀ (s : Store regs 12) (owned frame : Rows 12) (r a : ℕ) (st : State) (p : Point),
    s.heap = owned ∪ frame → owned.Disjoint frame →
    At s.heap r a st owned →
    p ∈ points st →
    s.reg ⟨0, by omega⟩ = .ptr r →
    s.reg ⟨1, by omega⟩ = .scalar p.1 →
    s.reg ⟨2, by omega⟩ = .scalar p.2 →
    ∃ t owned' st' work,
      delete.Runs s t work (spaceC * (1 + history st) + frame.keys.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      At t.heap r a st' owned' ∧
      model st' = (hp.delete (model st) p).ret ∧
      points st' = (points st).erase p ∧
      history st' = history st ∧
      (∀ oldA newA, owned.lookup a = some oldA → owned'.lookup a = some newA →
        newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11) ∧
      work + credit st' ≤ credit st + rate * (D (history st) + logBudget (history st + 1))
  /-- Bulk-release all rows owned by the resident except the stable bridge header `a`,
  resetting to `emptyState` while preserving `a[3]`, `a[5]`, `a[10]`, `a[11]` and `frame`. -/
  clear_runs : ∀ (s : Store regs 12) (owned frame : Rows 12) (r a : ℕ) (st : State),
    s.heap = owned ∪ frame → owned.Disjoint frame →
    At s.heap r a st owned →
    s.reg ⟨0, by omega⟩ = .ptr r →
    ∃ t owned' work,
      clear.Runs s t work s.size ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      At t.heap r a emptyState owned' ∧
      (∀ oldA newA, owned.lookup a = some oldA → owned'.lookup a = some newA →
        newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11) ∧
      work ≤ clearC * (1 + owned.keys.card)

end DCH.Unified
