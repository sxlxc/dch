module

public import DCH.Unified.Bootstrap.Functor.EpochState
import all DCH.Unified.Bootstrap.PrimaryCatalog
import Mathlib.Tactic

/-! Strengthen the primary initialization postcondition with the actual
bucket rows and the two saved cursors. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open Merger.Physical.BridgeCode

private theorem pair_safe {m : Rows 12} {w vs ids} (path : PairChain m w vs ids)
    (blank : ∀ z ∈ vs, z = (.nil, .nil) ∨ z = emptyBucket) :
    ∀ i ∈ ids, ∀ row, m.lookup i = some row →
      ∀ f : Fin 10, ∀ k, row (Fin.castAdd 2 f) = .ptr k → k ∈ m.keys := by
  induction path with
  | nil => simp
  | @cons i v next vs ids rd tail ih =>
    intro k hk row read f a ptr
    rcases List.mem_cons.mp hk with rfl | rest
    · obtain rfl := Option.some.inj (read.symm.trans rd)
      have live : next = .ptr a → a ∈ m.keys := by
        intro eq
        subst next
        cases tail with
        | cons read _ => exact Finmap.mem_of_lookup_eq_some read
      rcases blank v List.mem_cons_self with rfl | rfl <;> fin_cases f <;>
        simp [pairRow, emptyBucket] at ptr <;> exact live ptr
    · exact ih (fun z hz => blank z (.tail _ hz)) k rest row read f a ptr

private theorem pair_blank {m : Rows 12} {w vs ids} (path : PairChain m w vs ids) :
    ∀ i ∈ ids, BlankFrom m 3 i := by
  induction path with
  | nil => simp
  | cons rd _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | tail
    · intro row read f hf
      obtain rfl := Option.some.inj (read.symm.trans rd)
      fin_cases f <;> first | rfl | simp at hf
    · exact ih i tail

theorem last_bucket (i : ℕ) (is : List ℕ) :
    Arena.front is.reverse (.ptr i) = .ptr ((i :: is).getLast (by simp)) := by
  cases is with
  | nil => rfl
  | cons k ks =>
    rw [Arena.front, List.head?_reverse, List.getLast?_eq_some_getLast (by simp)]
    rfl

theorem initPrimary (J : PhysJoinDelete M) (j : ℕ) (big : 256 ≤ j) (u : Desk)
    (arg : u.reg 0 = .scalar (rankCapacity j : ℝ)) :
    ∃ t a l, primaryInit12.Runs u t (21 * rankCapacity j + 36) (u.size + rankCapacity j + 1) ∧
      t.heap = a ∪ u.heap ∧ a.Disjoint u.heap ∧ a.keys.card = rankCapacity j + 1 ∧
      PrimaryRep12 J (Outer.Catalog.Frame.empty M.toMergerSpec (Dynamic.OptimalPrimary M.toMergerSpec) j 0)
        TicketBook.empty ticketEmptyState.tkAddr ∅ a (t.reg 1) l ∧
      l.ranks = [] ∧ l.points = [] ∧ l.clean = ∅ ∧ RankShape l ∧ Tidy l ∧ Closed10 a.keys a ∧
      t.reg 2 = .ptr l.anchor ∧ t.reg 3 = .ptr l.anchor ∧
      t.reg 3 = Arena.front l.buckets.reverse (t.reg 1) := by
  obtain ⟨t, a, run, heap, dis, pairs⟩ := initHeaders12_runs u (rankCapacity j) arg
  have size := pairs.card
  rw [List.length_cons, List.length_replicate] at size
  obtain ⟨ids, keys, nodup, chain⟩ := pairs.chain
  have closed : Closed10 a.keys a := by
    intro k row read
    apply pair_safe chain _ k (List.mem_toFinset.mp (keys ▸ Finmap.mem_of_lookup_eq_some read)) row read
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · exact .inl h
    · exact .inr (List.eq_of_mem_replicate h)
  obtain ⟨front, spine, len⟩ := chain.spine
  cases ids with
  | nil => simp at len
  | cons i is =>
    have w : t.reg 1 = .ptr i := front
    rw [w] at chain
    cases chain with
    | @cons _ _ next _ _ rd tail =>
      let l : Layout j := ⟨a, ∅, i, is, [], [], [], [], ∅⟩
      have order : l.spine = i :: is := by simp [l, Layout.spine]
      let y := ((t.put 4 next).put 3 (.ptr i)).put 5 .nil
      have ev : anchorBegin.exec t = some y := by
        simp [anchorBegin, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, w, heap,
          Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd, pairRow, y]
      have lift (k row) (read : a.lookup k = some row) : t.heap.lookup k = some row := by
        rw [heap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read), read]
      obtain ⟨z, loop, out, keep, last⟩ := anchorLoop_runs (tail.mono lift) y rfl
        (by simp [y, Store.put]) (by simp [y, Store.put])
      let result := z.put 2 (z.reg 3)
      have finish : anchorEnd.exec z = some result := rfl
      have all := Routine.seq_runs 6 run (Routine.seq_runs 6 (anchorBegin.sound 6 ev).1
        (Routine.seq_runs 6 loop (anchorEnd.sound 6 finish).1))
      have resultHead : result.reg 1 = .ptr i := by simp [result, Store.put, keep, y, w]
      have length : is.length = rankCapacity j := by simpa using tail.spine.2.2
      have time : primaryInit12.Runs u result (21 * rankCapacity j + 36) (u.size + rankCapacity j + 1) := by
        refine all.mono ?_ ?_
        · simp only [anchorBegin, anchorEnd, ops, Script.cost, length]; omega
        · have sz := run.output_size
          have sy : y.size = t.size := rfl
          have sz' : z.size = t.size := by simp [Store.size, out]
          omega
      have resultLast : result.reg 3 = Arena.front l.buckets.reverse (result.reg 1) := by
        rw [resultHead]
        simp [result, Store.put, last, y, l]
      have anc : result.reg 3 = .ptr l.anchor := by
        rw [resultLast, resultHead, last_bucket]
        simp [Layout.anchor, Layout.beforeScan, l]
      refine ⟨result, a, l, time, out.trans heap, dis, size, ?_, rfl, rfl, rfl,
        ⟨trivial, .nil, rfl⟩, ?_, closed,
        (show result.reg 2 = result.reg 3 by simp [result, Store.put]).trans anc, anc, resultLast⟩
      case refine_2 =>
        refine ⟨?_, pair_blank tail, by simp [l], by simp [l]⟩
        intro r read f hf
        change a.lookup i = some r at read
        obtain rfl := Option.some.inj (read.symm.trans rd)
        fin_cases f <;> first | rfl | simp at hf
      refine ⟨big, by simp [l], fun _ m => (Finmap.notMem_empty m).elim, resultHead,
        order ▸ spine, order ▸ nodup, by rw [order, keys], ?_, Nat.zero_le _,
        bucketTable_empty tail 0, rfl, .nil, ?_, rfl, Nat.zero_le _, trivial,
        rfl, List.nodup_nil, Nat.zero_le _, ?_, by simp [BlankMarks, l], ?_⟩
      · simpa [l] using tail.spine.2.2
      · intro v m; simp [l] at m
      · exact ⟨_, rd, by simp [l, pairRow, firstSlot, Arena.front], by simp [l, pairRow, Arena.front],
          by simp [l, pairRow]; exact .nil⟩
      · intro p hp
        obtain ⟨i, hi⟩ := hp
        cases hi

end DCH.Unified.Bootstrap.Functor
