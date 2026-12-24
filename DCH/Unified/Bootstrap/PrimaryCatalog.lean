module

public import DCH.Unified.Bootstrap.PrimaryTourney
public import DCH.Unified.Bootstrap.PrimaryChunkTree
public import DCH.Parametric.RecordKernel
public import DCH.Parametric.TaggedKernel
import Mathlib.Tactic

/-! Physical representation of a fixed-epoch primary catalog.
A single field-2 spine covers the header, bucket headers, active and free
slot descriptors, and the backward scan chain. Block and chunk allocations
have their own disjoint footprints, separate from this spine. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryCatalog
open PointerMachine HeapFrame PrimaryTicket PrimaryCallList PrimaryChunkDLL
open Kinetic Parametric Parametric.Outer Parametric.Outer.Catalog
open Merger.Physical.BridgeCode
open scoped Classical

variable {σ : Type} {mergerOps : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {H : Type} {D : ℕ → ℕ} {hs : Merger.Spec mergerOps rep φ C} {A : Instance H D}
  {M : PhysMerger} {j : ℕ}

def BucketLinks (m : Rows 12) (rank : ℕ) : List (Slot j) → Prop
  | [] => True
  | v :: vs => (∃ r, m.lookup v.addr = some r ∧ r 6 = .scalar rank ∧ r 8 = firstSlot vs ∧ r 11 = firstSlot vs) ∧
      BucketLinks m rank vs

/-- Rank lists are padded by empty buckets to the reserved capacity. -/
def BucketTable (m : Rows 12) (ranks : List (List (Slot j))) : ℕ → List ℕ → Prop
  | _, [] => True
  | k, i :: is =>
    let vs := ranks[k]?.getD []
    (∃ r, m.lookup i = some r ∧ r 0 = firstSlot vs ∧ r 1 = .scalar vs.length) ∧
    BucketLinks m k vs ∧ BucketTable m ranks (k+1) is

/-- The recursive partition is also the order in which the physical
clear loop can discard the block and chunk footprints. -/
inductive Slots12 (J : PhysJoinDelete M) (b : TicketBook) (tk : ℕ → ℕ) (keys : Finset ℕ) (m : Rows 12) :
    List (Slot j) → Rows 12 → Prop
  | nil : Slots12 J b tk keys m [] ∅
  | cons {v vs rest}
      (stored : Slot.Stored J b tk keys v) (links : v.Links m (firstSlot vs))
      (dc : v.chunkRows.Disjoint (v.blockRows ∪ rest)) (db : v.blockRows.Disjoint rest)
      (tail : Slots12 J b tk keys m vs rest) :
      Slots12 J b tk keys m (v :: vs) (v.chunkRows ∪ (v.blockRows ∪ rest))

theorem Slots12.space {J : PhysJoinDelete M} {b tk keys m a} {vs : List (Slot j)}
    (h : Slots12 J b tk keys m vs a) :
    a.keys.card ≤ (2 * J.C + 3) * (vs.map Slot.weight).sum ∧
      vs.length ≤ (vs.map Slot.weight).sum := by
  induction h with
  | nil => simp
  | @cons v vs rest stored _ dc db _ ih =>
    obtain ⟨block, tree, chain, pos, _⟩ := stored
    have chunk := tree.card_eq.2
    unfold totalPts at chunk
    rw [← List.length_flatten, chain] at chunk
    have live := ChainTree.chain_size v.live
    have size := (Finset.card_le_card (J.live_sub_hist block)).trans (J.hist_le_weight block)
    have budget := (Block12.space J block).trans (Nat.mul_le_mul_left J.C
      (show 1 + v.weight ≤ 2 * v.weight by omega))
    rw [rows_union_card dc, rows_union_card db, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    constructor
    · nlinarith only [chunk, live, size, budget, ih.1]
    · omega

def BlankMarks (tickets : Rows 12) : Prop :=
  ∀ i r, tickets.lookup i = some r → r 7 = .nil ∧ r 8 = .nil ∧ r 9 = .nil

structure Layout (j : ℕ) where
  metadata : Rows 12
  owned : Rows 12
  header : ℕ
  buckets : List ℕ
  ranks : List (List (Slot j))
  free : List ℕ
  points : List Point
  scan : List ℕ
  clean : Rows 12

def Layout.spine (l : Layout j) :=
  l.header :: (l.buckets ++ l.ranks.flatten.map Slot.addr ++ l.free ++ l.scan.reverse)

def Layout.potential (l : Layout j) := (l.ranks.flatten.map Slot.phi).sum

structure PrimaryRep12 (J : PhysJoinDelete M) (s : Catalog.Frame hs A j) (b : TicketBook) (tk : ℕ → ℕ)
    (tickets primRows : Rows 12) (head : Word) (l : Layout j) : Prop where
  large : 256 ≤ j
  heap : primRows = l.owned ∪ l.metadata
  separate : l.owned.Disjoint l.metadata
  root : head = .ptr l.header
  spine : Arena.SpineAt 2 l.metadata l.spine
  unique : l.spine.Nodup
  keys : l.metadata.keys = l.spine.toFinset
  count : l.buckets.length = rankCapacity j
  fit : l.ranks.length ≤ l.buckets.length
  table : BucketTable l.metadata l.ranks 0 l.buckets
  routes : l.ranks.map (List.map Slot.route) = s.epoch.head.ranks
  slots : Slots12 J b tk tickets.keys l.metadata l.ranks.flatten l.owned
  matchesFrame : ∀ v ∈ l.ranks.flatten, v.Matches s
  weight : (l.ranks.flatten.map Slot.weight).sum = s.epoch.count
  unused : l.free.length ≤ s.epoch.count
  available : Arena.SpineAt 7 l.metadata l.free
  live : l.points.toFinset = s.epoch.lines
  nodup : l.points.Nodup
  length : l.points.length ≤ s.epoch.count
  path : ∃ row, l.metadata.lookup l.header = some row ∧
    row 3 = firstSlot l.ranks.flatten ∧ row 4 = Arena.front l.free .nil ∧
    LivePath12 (ticketDir b tk) l.metadata tickets .nil (row 0) (row 1) l.points l.scan l.clean
  reset : BlankMarks l.clean
  marks : ∀ p ∈ b.domain, ∃ row, tickets.lookup (tk (b.tag p)) = some row ∧
    (if p ∈ s.epoch.lines then
       ∃ v ∈ l.ranks.flatten, p ∈ v.live ∧ row 7 = .ptr (v.handle p) ∧ row 8 = .ptr v.addr ∧
         ∃ i, (p, i) ∈ l.points.zip l.scan ∧ row 9 = .ptr i
     else row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil)

variable {J : PhysJoinDelete M} {s : Catalog.Frame hs A j} {b : TicketBook} {tk : ℕ → ℕ}
  {tickets primRows : Rows 12} {head : Word} {l : Layout j}

theorem PrimaryRep12.space (h : PrimaryRep12 J s b tk tickets primRows head l) :
    primRows.keys.card ≤ (2 * J.C + 6) * s.epoch.count + rankCapacity j + 1 := by
  obtain ⟨_, _, _, _, path⟩ := h.path
  have len := path.info.2.2.1
  have mem := h.slots.space
  rw [h.weight] at mem
  rw [h.heap, rows_union_card h.separate, h.keys, List.toFinset_card_of_nodup h.unique]
  simp only [Layout.spine, List.length_cons, List.length_append, List.length_map, List.length_reverse, h.count]
  have := h.unused
  have := h.length
  rw [Nat.add_mul] at mem
  rw [Nat.add_mul]
  omega

theorem PrimaryRep12.linear (h : PrimaryRep12 J s b tk tickets primRows head l) :
    primRows.keys.card ≤ (2 * J.C + 6) * (s.epoch.count + 2^j) := by
  have a := h.space
  have bnd := rankCapacity_le j h.large
  have pow : j < 2^j := Nat.lt_two_pow_self
  rw [Nat.mul_add]
  have extra := Nat.mul_le_mul_right (2^j) (show 6 ≤ 2 * J.C + 6 by omega)
  omega

theorem PrimaryRep12.scan_runs (h : PrimaryRep12 J s b tk tickets primRows head l)
    (u : Desk) {frame : Rows 12} (input : u.reg 0 = head)
    (eq : u.heap = primRows ∪ (tickets ∪ frame)) (sep : primRows.Disjoint tickets) :
    ∃ t a, primaryScan12.Runs u t (21 * l.points.length + 8) (u.size + l.points.length) ∧
      t.heap = a ∪ u.heap ∧ a.Disjoint u.heap ∧ a.keys.card = l.points.length ∧
      ScanList12 a (t.reg 1) l.points ∧ l.points.toFinset = s.epoch.lines ∧
      21 * l.points.length + 8 ≤ 21 * s.epoch.count + 8 := by
  obtain ⟨r, rd, _, _, path⟩ := h.path
  have sub : ∀ i row, l.metadata.lookup i = some row → u.heap.lookup i = some row := by
    intro i row read
    have m := Finmap.mem_of_lookup_eq_some read
    rw [eq, h.heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr m)),
      Finmap.lookup_union_right (fun x => h.separate i x m), read]
  have src : ScanBack12 u.heap (r 1) l.points.reverse := by
    rw [← List.append_nil l.points.reverse]
    apply path.backward sub _ .nil
    intro i row read
    have m := Finmap.mem_of_lookup_eq_some read
    exact ⟨row, by rw [eq, Finmap.lookup_union_right (fun x => sep i x m), Finmap.lookup_union_left m, read], rfl, rfl⟩
  obtain ⟨t, a, step, heap, dis, card, list⟩ := primaryScan12_runs u (input.trans h.root) (sub _ _ rd) src
  exact ⟨t, a, step, heap, dis, card, list, h.live, by have := h.length; omega⟩


private theorem bucketTable_empty {a w n ids}
    (c : PairChain a w (List.replicate n emptyBucket) ids) (k : ℕ) :
    BucketTable (j := j) a [] k ids := by
  induction n generalizing ids w k with
  | zero => cases c; trivial
  | succ n ih =>
    rw [List.replicate_succ] at c
    cases c with
    | cons rd tail =>
      simp only [BucketTable, List.getElem?_nil, Option.getD_none]
      exact ⟨⟨_, rd, by simp [pairRow, emptyBucket, firstSlot, Arena.front],
        by simp [pairRow, emptyBucket]⟩, trivial, ih tail (k+1)⟩

def anchorBegin : Script 8 12 :=
  ops [.read 1 2 4, .assignment (.copy 1 3), .assignment (.clear 5)]
def anchorStep : Script 8 12 := ops [.assignment (.copy 4 3), .read 4 2 4]
def anchorLoop : Routine 8 12 := .repeatUntil (.equal 4 5) 6 (anchorStep.code 6)
def anchorEnd : Script 8 12 := ops [.assignment (.copy 3 2)]

/-- Keep the last bucket in register 3. Initially it is also the
predecessor of the backward scan chain, returned in register 2. -/
def primaryInit12 : Routine 8 12 := .seq 6 initHeaders12
  (.seq 6 (anchorBegin.code 6) (.seq 6 anchorLoop (anchorEnd.code 6)))

private theorem anchorLoop_runs {a w vs ids} (h : PairChain a w vs ids) (s : Desk)
    (heap : s.heap = a) (arg : s.reg 4 = w) (nil : s.reg 5 = .nil) :
    ∃ t, anchorLoop.Runs s t (6 * ids.length + 1) s.size ∧ t.heap = a ∧ t.reg 1 = s.reg 1 ∧
      t.reg 3 = Arena.front ids.reverse (s.reg 3) := by
  induction h generalizing s with
  | nil =>
    have done_ : (Comparison.equal (4 : Fin 8) 5).target s = some true := by
      simp [Comparison.target, arg, nil]
    exact ⟨s, Routine.until_done done_, heap, rfl, rfl⟩
  | @cons i v next vs ids rd _ ih =>
    have go : (Comparison.equal (4 : Fin 8) 5).target s = some false := by
      simp [Comparison.target, arg, nil]
    let y := (s.put 3 (.ptr i)).put 4 next
    have ev : anchorStep.exec s = some y := by
      simp [anchorStep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, arg, heap, rd, pairRow, y]
    obtain ⟨t, run, out, head, last⟩ := ih y heap (by simp [y, Store.put]) (by simp [y, Store.put, nil])
    refine ⟨t, (Routine.until_step go (anchorStep.sound 6 ev).1 run).mono ?_ ?_, out,
      head.trans (by simp [y, Store.put]), ?_⟩
    · simp only [anchorStep, ops, Script.cost, List.length_cons]; omega
    · simp [show y.size = s.size from rfl]
    · rw [last, List.reverse_cons]
      cases ids.reverse <;> simp [Arena.front, y, Store.put]

theorem primaryInit12_runs (J : PhysJoinDelete M) (hs : Merger.Spec mergerOps rep φ C)
    (A : Instance H D) (j base : ℕ) (big : 256 ≤ j) (u : Desk)
    {frame : Rows 12} (eq : u.heap = tickets ∪ frame)
    {rt count power all ts} (book : TicketRep12 tickets b rt count power all ts)
    (blank : BlankMarks tickets) (arg : u.reg 0 = .scalar (rankCapacity j : ℝ)) :
    ∃ t a l, primaryInit12.Runs u t (21 * rankCapacity j + 36) (u.size + rankCapacity j + 1) ∧
      t.heap = a ∪ (tickets ∪ frame) ∧ a.Disjoint (tickets ∪ frame) ∧
      a.keys.card = rankCapacity j + 1 ∧
      PrimaryRep12 J (Catalog.Frame.empty hs A j base) b ts.tkAddr tickets a (t.reg 1) l ∧
      l.potential = 0 ∧ t.reg 2 = t.reg 3 ∧ t.reg 3 = Arena.front l.buckets.reverse (t.reg 1) := by
  obtain ⟨t, a, run, heap, dis, pairs⟩ := initHeaders12_runs u (rankCapacity j) arg
  have size := pairs.card
  rw [List.length_cons, List.length_replicate] at size
  obtain ⟨ids, keys, nodup, chain⟩ := pairs.chain
  obtain ⟨front, spine, len⟩ := chain.spine
  cases ids with
  | nil => simp at len
  | cons i is =>
    have w : t.reg 1 = .ptr i := front
    rw [w] at chain
    cases chain with
    | @cons _ _ next _ _ rd tail =>
      let l : Layout j := ⟨a, ∅, i, is, [], [], [], [], tickets⟩
      have order : l.spine = i :: is := by simp [l, Layout.spine]
      rw [eq] at heap dis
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
      refine ⟨result, a, l, time, out.trans heap, dis, size, ?_, rfl, by simp [result, Store.put], resultLast⟩
      refine ⟨big, by simp [l], fun _ m => (Finmap.notMem_empty m).elim, resultHead,
        order ▸ spine, order ▸ nodup, by rw [order, keys], ?_, Nat.zero_le _,
        bucketTable_empty tail 0, rfl, .nil, ?_, rfl, Nat.zero_le _, trivial,
        rfl, List.nodup_nil, Nat.zero_le _, ?_, blank, ?_⟩
      · simpa [l] using tail.spine.2.2
      · intro v m; simp [l] at m
      · exact ⟨_, rd, by simp [l, pairRow, firstSlot, Arena.front], by simp [l, pairRow, Arena.front],
          by simp [l, pairRow]; exact .nil⟩
      · intro p hp
        obtain ⟨r, read, _⟩ := book.pointAt12 hp
        refine ⟨r, read, ?_⟩
        rw [ite_eq_right (show p ∉ (Catalog.Frame.empty hs A j base).epoch.lines from Finset.notMem_empty p)]
        exact blank _ _ read


/-- Isolate a block and a closed directory from an arbitrary, possibly
non-closed frame. This also works during teardown with stale metadata links. -/
theorem blockSafe {u : PointerMachine.Store (J.regs + 1) 12} {a f bases : Rows 12}
    {d root handle hist live weight phi}
    (block : Block12 J d root handle hist live weight phi a)
    (heap : u.heap = a ∪ f) (dis : a.Disjoint f)
    (inc : ∀ i r, bases.lookup i = some r → f.lookup i = some r)
    (closed : Closed10 bases.keys bases) (hits : ∀ p ∈ hist, d.base p ∈ bases.keys)
    (args : ∀ i : Fin J.regs, ∀ k, u.base.reg i = .ptr k → k ∈ a.keys) :
    CallSafe12 u := by
  have subset : bases.keys ⊆ f.keys := by
    intro i m
    obtain ⟨r, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (inc i r rd))
  have ab : a.Disjoint bases := fun i m n => dis i m (Finmap.mem_keys.mp (subset (Finmap.mem_keys.mpr n)))
  let tail := PrimaryRBTree.restrictRows f (f.keys \ bases.keys)
  have bt : bases.Disjoint tail := by
    rw [rows_disjoint_iff_keys, show tail = _ from rfl]
    simp only [tail, PrimaryRBTree.restrictRows_keys]
    exact Finset.disjoint_left.mpr fun i hi m => (Finset.mem_sdiff.mp (Finset.mem_inter.mp m).2).2 hi
  have split : f = bases ∪ tail := by
    apply Finmap.ext_lookup; intro i
    by_cases m : i ∈ bases
    · obtain ⟨r, rd⟩ := Finmap.mem_iff.mp m
      rw [Finmap.lookup_union_left m, rd, inc i r rd]
    · rw [Finmap.lookup_union_right m]
      by_cases n : i ∈ f
      · simp [tail, PrimaryRBTree.restrictRows, Finmap.mem_keys, n, m]
      · simp [tail, PrimaryRBTree.restrictRows, Finmap.mem_keys, n, Finmap.lookup_eq_none.mpr n]
  have atail := (rows_disjoint_union_right.mp (split ▸ dis : a.Disjoint (bases ∪ tail))).2
  refine ⟨a ∪ bases, tail, by rw [heap, split, rows_union_assoc],
    rows_disjoint_union_left.mpr ⟨atail, bt⟩, ?_, ?_⟩
  · intro i k hk; rw [Finmap.keys_union]; exact Finset.mem_union_left _ (args i k hk)
  · intro i r rd field k ptr
    rw [Finmap.keys_union]
    by_cases m : i ∈ a
    · rw [Finmap.lookup_union_left m] at rd
      have read : (Barrier.projectN 2 a).lookup i = some (Barrier.projectRow 2 r) := by
        rw [Barrier.projectN_lookup, rd]; rfl
      rcases J.closed_ptrs block i _ read field k ptr with localKey | ⟨p, hp, rfl⟩
      · rw [Barrier.projectN_keys] at localKey; exact Finset.mem_union_left _ localKey
      · exact Finset.mem_union_right _ (hits p hp)
    · rw [Finmap.lookup_union_right m] at rd
      exact Finset.mem_union_right _ (closed i r rd field k ptr)

section Clear
variable (J : PhysJoinDelete M)

abbrev ClearRegs := J.regs + 1 + 11
abbrev ClearStore := PointerMachine.Store (ClearRegs J) 12
def auxReg (i : Fin 11) : Fin (ClearRegs J) := Fin.natAdd (J.regs + 1) i
def callReg (i : Fin (J.regs + 1)) : Fin (ClearRegs J) := Fin.castAdd 11 i
abbrev rootReg := callReg J (Fin.castAdd 1 (port J 9))

@[simp] theorem aux_inj {i k : Fin 11} : auxReg J i = auxReg J k ↔ i = k := by
  simp [auxReg, Fin.ext_iff]

@[simp] theorem aux_ne_call (i k) : auxReg J i ≠ callReg J k := by
  intro e; have z := congrArg Fin.val e; simp [auxReg, callReg] at z; omega

@[simp] theorem call_ne_aux (k i) : callReg J k ≠ auxReg J i := (aux_ne_call J i k).symm

def scratchList := (List.finRange (J.regs + 1)).map (callReg J)

def loadSlot : Script (ClearRegs J) 12 :=
  ops [.read (auxReg J 0) 0 (rootReg J), .read (auxReg J 0) 1 (auxReg J 3),
    .read (auxReg J 0) 3 (auxReg J 4), .read (auxReg J 0) 7 (auxReg J 0)]

def slotChunks := freeChunkTree12 (auxReg J 3) (auxReg J 4) (auxReg J 5) (auxReg J 6)
  (auxReg J 7) (auxReg J 2) (auxReg J 8) (auxReg J 9)

def clearSlot12 : Routine (ClearRegs J) 12 :=
  .seq (auxReg J 9) ((ClearRegisters.code (scratchList J)).code (auxReg J 9))
    (.seq (auxReg J 9) ((loadSlot J).code (auxReg J 9))
      (.seq (auxReg J 9) ((reclaim12 J).bank 11) (slotChunks J)))

def clearRate := 2 * (J.regs + 1) + J.C + 96

theorem clearSlot12_runs (u : ClearStore J) {v : Slot j} {f bases : Rows 12} {next : Word}
    (stored : Slot.Stored J b tk tickets.keys v)
    (data : v.Links f next) (eq : u.heap = v.blockRows ∪ (v.chunkRows ∪ f))
    (dis : v.blockRows.Disjoint (v.chunkRows ∪ f)) (sep : v.chunkRows.Disjoint f)
    (baseSub : ∀ i r, bases.lookup i = some r → f.lookup i = some r)
    (closed : Closed10 bases.keys bases) (includes : tickets.keys ⊆ bases.keys)
    (cur : u.reg (auxReg J 0) = .ptr v.addr) (zero : u.reg (auxReg J 2) = .nil) :
    ∃ t work, (clearSlot12 J).Runs u t work (u.size + 1) ∧
      work ≤ clearRate J + J.C * v.blockRows.keys.card + 34 * v.chunkRows.keys.card ∧
      t.heap = f ∧ t.reg (auxReg J 0) = next ∧ t.reg (auxReg J 1) = u.reg (auxReg J 1) ∧
      t.reg (auxReg J 2) = .nil := by
  obtain ⟨block, tree, _, _, hist⟩ := stored
  obtain ⟨r, read, r0, r1, r3, _, _, r7⟩ := data
  let u₁ := ClearRegisters.clean u (scratchList J)
  have init := ClearRegisters.runs u (scratchList J) (auxReg J 9)
  have keep (i) : u₁.reg (auxReg J i) = u.reg (auxReg J i) := by
    simp [u₁, ClearRegisters.clean, scratchList]
  have zeroed (i) : u₁.reg (callReg J i) = .nil := by
    have m : callReg J i ∈ scratchList J := List.mem_map_of_mem (List.mem_finRange i)
    simp [u₁, ClearRegisters.clean, m]
  have m := Finmap.mem_of_lookup_eq_some read
  have rd : u₁.heap.lookup v.addr = some r := by
    change u.heap.lookup _ = _
    rw [eq, Finmap.lookup_union_right (fun h => dis _ h (Finmap.mem_union.mpr (.inr m))),
      Finmap.lookup_union_right (fun h => sep _ h m), read]
  let u₂ := (((u₁.put (rootReg J) (.ptr v.root)).put (auxReg J 3) v.rb).put
    (auxReg J 4) v.first).put (auxReg J 0) next
  have ev : (loadSlot J).exec u₁ = some u₂ := by
    simp [loadSlot, ops, Script.exec, Atom.exec, Store.put, rootReg, keep, cur, rd, r0, r1, r3, r7, u₂]
  have load := (loadSlot J).sound (auxReg J 9) ev
  have root : u₂.base.base.reg (port J 9) = .ptr v.root := by
    change u₂.reg (rootReg J) = _
    simp [u₂, Store.put, rootReg]
  have safe : CallSafe12 (R := J.regs) (u₂.base (K := 11)) := by
    refine blockSafe block eq dis ?_ closed (fun p hp => includes (hist p hp).2) ?_
    · intro i row lookup
      have sub := baseSub i row lookup
      rw [Finmap.lookup_union_right (fun h => sep i h (Finmap.mem_of_lookup_eq_some sub)), sub]
    · intro i k hk
      change u₂.reg (callReg J (Fin.castAdd 1 i)) = .ptr k at hk
      by_cases e : callReg J (Fin.castAdd 1 i) = rootReg J
      · rw [e] at hk
        obtain rfl := Word.ptr.inj (root.symm.trans hk)
        obtain ⟨_, lookup, _⟩ := J.root_chain block
        simpa using Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lookup)
      · simp [u₂, Store.put, Function.update_of_ne e, zeroed] at hk
  obtain ⟨u₃, w, rel, heap, cost⟩ := reclaim12_runs J _ safe block eq dis root
  have bank := Routine.bank_runs _ (u₂.extra (K := 11)) rel
  rw [PointerMachine.Store.extend_base] at bank
  let u₄ := u₃.extend (u₂.extra (K := 11))
  have kept (i) : u₄.reg (auxReg J i) = u₂.reg (auxReg J i) := by
    simp [u₄, Store.extend, Store.extra, auxReg]
  have distinct : [auxReg J 3, auxReg J 4, auxReg J 5, auxReg J 6, auxReg J 7,
      auxReg J 2, auxReg J 8, auxReg J 9].Nodup := by simp
  have nil : u₄.reg (auxReg J 2) = .nil := by rw [kept]; simp [u₂, Store.put, keep, zero, rootReg]
  obtain ⟨t, wc, sweep, price, out, held⟩ := freeChunkTree12_runs distinct u₄ heap sep tree
    (by rw [kept]; simp [u₂, Store.put]) (by rw [kept]; simp [u₂, Store.put]) nil
  have run := Routine.seq_runs (auxReg J 9) init
    (Routine.seq_runs (auxReg J 9) load.1 (Routine.seq_runs (auxReg J 9) bank sweep))
  refine ⟨t, _, run.mono le_rfl ?_, ?_, out, ?_, ?_, ?_⟩
  · have a : u₁.size = u.size := rfl
    have b : (u₂.base (K := 11)).size = u.size := rfl
    have c : u₄.size ≤ u.size + 1 := bank.output_size
    omega
  · have card := tree.card_eq.1
    simp only [scratchList, List.length_map, List.length_finRange, loadSlot, ops, Script.cost, clearRate]
    rw [Nat.mul_add, Nat.mul_one] at cost
    omega
  · rw [held _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), kept]
    simp [u₂, Store.put]
  · rw [held _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), kept]
    simp [u₂, Store.put, keep, rootReg]
  · exact (held _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans nil


def clearSlots12 : Routine (ClearRegs J) 12 :=
  .repeatUntil (.equal (auxReg J 0) (auxReg J 2)) (auxReg J 9) (clearSlot12 J)

theorem clearSlots12_runs {keys m a f bases : Rows 12} {vs : List (Slot j)}
    (slots : Slots12 J b tk keys.keys m vs a) (u : ClearStore J)
    (eq : u.heap = a ∪ f) (dis : a.Disjoint f)
    (metaSub : ∀ i row, m.lookup i = some row → f.lookup i = some row)
    (baseSub : ∀ i row, bases.lookup i = some row → f.lookup i = some row)
    (closed : Closed10 bases.keys bases) (includes : keys.keys ⊆ bases.keys)
    (cur : u.reg (auxReg J 0) = firstSlot vs) (zero : u.reg (auxReg J 2) = .nil) :
    ∃ t work, (clearSlots12 J).Runs u t work (u.size + 1) ∧
      work ≤ (clearRate J + 2) * vs.length + (J.C + 34) * a.keys.card + 1 ∧
      t.heap = f ∧ t.reg (auxReg J 1) = u.reg (auxReg J 1) ∧ t.reg (auxReg J 2) = .nil := by
  induction slots generalizing u with
  | nil =>
    have done_ : (Comparison.equal (auxReg J 0) (auxReg J 2)).target u = some true := by
      simp [Comparison.target, cur, zero, firstSlot, Arena.front]
    exact ⟨u, 1, (Routine.until_done (body := clearSlot12 J) (reg := auxReg J 9) done_).mono
      le_rfl (by omega), by simp, by simpa using eq, rfl, zero⟩
  | @cons v vs rest stored links dc db _ ih =>
    have arg : u.reg (auxReg J 0) = .ptr v.addr := cur
    have go : (Comparison.equal (auxReg J 0) (auxReg J 2)).target u = some false := by
      simp [Comparison.target, arg, zero]
    obtain ⟨cb, cr⟩ := rows_disjoint_union_right.mp dc
    obtain ⟨cf, bf, rf⟩ := (show v.chunkRows.Disjoint f ∧ v.blockRows.Disjoint f ∧ rest.Disjoint f from
      by simpa only [rows_disjoint_union_left] using dis)
    have start : u.heap = v.blockRows ∪ (v.chunkRows ∪ (rest ∪ f)) := by
      rw [eq, ← rows_union_assoc v.chunkRows, rows_union_comm cb]
      simp only [rows_union_assoc]
    have lift (i row) (h : f.lookup i = some row) : (rest ∪ f).lookup i = some row := by
      rw [Finmap.lookup_union_right (fun z => rf i z (Finmap.mem_of_lookup_eq_some h)), h]
    have linked : v.Links (rest ∪ f) (firstSlot vs) := by
      obtain ⟨r, rd, data⟩ := links
      exact ⟨r, lift _ _ (metaSub _ _ rd), data⟩
    obtain ⟨t, k, step, paid, heap, next, headEq, nil⟩ :=
      clearSlot12_runs J (tickets := keys) u stored linked start
        (by simp only [rows_disjoint_union_right]; exact ⟨rows_disjoint_comm cb, db, bf⟩)
        (rows_disjoint_union_right.mpr ⟨cr, cf⟩) (fun i r h => lift i r (baseSub _ _ h))
        closed includes arg zero
    obtain ⟨z, k', tail, tailCost, final, head', nil'⟩ := ih t heap rf next nil
    have le : t.size ≤ u.size := by
      unfold PointerMachine.Store.size
      rw [start, heap, rows_union_card (rows_disjoint_union_right.mpr
        ⟨rows_disjoint_comm cb, rows_disjoint_union_right.mpr ⟨db, bf⟩⟩),
        rows_union_card (rows_disjoint_union_right.mpr ⟨cr, cf⟩)]
      omega
    refine ⟨z, _, (Routine.until_step go step tail).mono le_rfl (by omega), ?_, final,
      head'.trans headEq, nil'⟩
    rw [List.length_cons, rows_union_card dc, rows_union_card db]
    nlinarith only [paid, tailCost, Nat.zero_le v.blockRows.keys.card,
      Nat.zero_le (J.C * v.chunkRows.keys.card)]

def scrubStart : Script 8 12 := ops [.read 1 0 0, .assignment (.clear 2)]
def scrubEnd : Script 8 12 := ops [.read 1 3 0]
def scrub12 : Routine 8 12 := .seq 6 (scrubStart.code 6) (.seq 6 scrubLoop (scrubEnd.code 6))

theorem scrub12_runs (h : PrimaryRep12 J s b tk tickets primRows head l)
    (u : Desk) {frame : Rows 12} (eq : u.heap = tickets ∪ (primRows ∪ frame))
    (dis : tickets.Disjoint (primRows ∪ frame)) (ptr : u.reg 1 = head) :
    ∃ t, scrub12.Runs u t (12 * l.points.length + 9) u.size ∧
      t.heap = l.clean ∪ (primRows ∪ frame) ∧ l.clean.Disjoint (primRows ∪ frame) ∧
      t.reg 0 = firstSlot l.ranks.flatten ∧ t.reg 1 = head ∧ t.reg 2 = .nil := by
  obtain ⟨row, read, first, _, path⟩ := h.path
  have sub (i r) (rd : l.metadata.lookup i = some r) : (primRows ∪ frame).lookup i = some r := by
    have m := Finmap.mem_of_lookup_eq_some rd
    rw [h.heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr m)),
      Finmap.lookup_union_right (fun z => h.separate _ z m), rd]
  have rm := Finmap.mem_of_lookup_eq_some (sub _ _ read)
  have rd : u.heap.lookup l.header = some row := by
    rw [eq, Finmap.lookup_union_right (fun z => dis _ z rm), sub _ _ read]
  let v := (u.put 0 (row 0)).put 2 .nil
  have ev : scrubStart.exec u = some v := by
    simp [scrubStart, ops, Script.exec, Atom.exec, Assignment.eval, ptr, h.root, rd, v]
  obtain ⟨w, step, heap, sep, keep⟩ :=
    scrubLoop_runs path v eq dis sub (by simp [v, Store.put]) (by simp [v, Store.put])
  have rw' : w.heap.lookup l.header = some row := by
    rw [heap, Finmap.lookup_union_right (fun z => sep _ z rm), sub _ _ read]
  have header : w.reg 1 = head := (keep 1 (by decide) (by decide)).trans (by simp [v, Store.put, ptr])
  have zero : w.reg 2 = .nil := (keep 2 (by decide) (by decide)).trans (by simp [v, Store.put])
  let z := w.put 0 (firstSlot l.ranks.flatten)
  have ev' : scrubEnd.exec w = some z := by
    simp [scrubEnd, ops, Script.exec, Atom.exec, header, h.root, rw', first, z]
  have run := Routine.seq_runs 6 (scrubStart.sound 6 ev).1 (Routine.seq_runs 6 step (scrubEnd.sound 6 ev').1)
  refine ⟨z, run.mono ?_ ?_, heap, sep, by simp [z, Store.put], by simp [z, Store.put, header],
    by simp [z, Store.put, zero]⟩
  · simp only [scrubStart, scrubEnd, ops, Script.cost]; omega
  · have same : v.size = u.size := rfl
    have := step.output_size
    omega

def scrubBank : Fin 8 ↪ Fin (ClearRegs J) :=
  ⟨fun i => auxReg J (Fin.castAdd 3 i), by
    intro x y e; rw [aux_inj] at e; exact Fin.ext (congrArg (@Fin.val 11) e)⟩

def sweepMetadata12 := sweepChain12 (auxReg J 1) (auxReg J 3) (auxReg J 2) 2

def primaryClear12 : Routine (ClearRegs J) 12 :=
  .seq (auxReg J 9) (RegisterMap.program scrub12 (scrubBank J))
    (.seq (auxReg J 9) (clearSlots12 J) (sweepMetadata12 J))

theorem primaryClear12_runs (h : PrimaryRep12 J s b tk tickets primRows head l)
    (u : ClearStore J) {nav frame : Rows 12}
    (eq : u.heap = tickets ∪ (primRows ∪ (nav ∪ frame)))
    (dis : tickets.Disjoint (primRows ∪ (nav ∪ frame))) (sep : primRows.Disjoint (nav ∪ frame))
    (closed : Closed10 (l.clean ∪ nav).keys (l.clean ∪ nav))
    (ptr : u.reg (auxReg J 1) = head) :
    ∃ t work, (primaryClear12 J).Runs u t work (u.size + 1) ∧
      t.heap = l.clean ∪ (nav ∪ frame) ∧ l.clean.Disjoint (nav ∪ frame) ∧
      BlankMarks l.clean ∧ l.clean.keys = tickets.keys ∧
      Barrier.projectN 6 l.clean = Barrier.projectN 6 tickets ∧
      (∀ i r, tickets.lookup i = some r → ∃ r', l.clean.lookup i = some r' ∧
        ∀ k : Fin 12, k ≠ 7 → k ≠ 8 → k ≠ 9 → r' k = r k) ∧
      work ≤ 12 * l.points.length + (clearRate J + 2) * l.ranks.flatten.length +
        (J.C + 34) * l.owned.keys.card + 4 * l.metadata.keys.card + 13 := by
  obtain ⟨_, _, _, _, path⟩ := h.path
  obtain ⟨_, _, _, keys, proj, same⟩ := path.info
  obtain ⟨v, scrub, heap, cleanDis, active, header, nil⟩ :=
    scrub12_runs J h (RegisterMap.gather (scrubBank J) u) eq dis ptr
  have run₁ := RegisterMap.runs scrub12 (scrubBank J) u.reg scrub
  rw [RegisterMap.store_gather] at run₁
  let w := RegisterMap.store (scrubBank J) u.reg v
  have reg (i : Fin 8) : w.reg (scrubBank J i) = v.reg i := RegisterMap.inside ..
  let f := l.clean ∪ (nav ∪ frame)
  obtain ⟨cp, cf⟩ := rows_disjoint_union_right.mp cleanDis
  have pf : primRows.Disjoint f := rows_disjoint_union_right.mpr ⟨rows_disjoint_comm cp, sep⟩
  have wp : w.heap = primRows ∪ f := by
    change v.heap = _
    rw [heap, ← rows_union_assoc, rows_union_comm cp, rows_union_assoc]
  rw [h.heap] at wp pf
  obtain ⟨ofr, mf⟩ := rows_disjoint_union_left.mp pf
  have metaSub (i r) (rd : l.metadata.lookup i = some r) : (l.metadata ∪ f).lookup i = some r := by
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  have baseSub (i r) (rd : (l.clean ∪ nav).lookup i = some r) : (l.metadata ∪ f).lookup i = some r := by
    have rf : f.lookup i = some r := by
      dsimp only [f]; rw [← rows_union_assoc, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
    rw [Finmap.lookup_union_right (fun m => mf i m (Finmap.mem_of_lookup_eq_some rf)), rf]
  have incl : tickets.keys ⊆ (l.clean ∪ nav).keys := by rw [Finmap.keys_union, keys]; exact Finset.subset_union_left
  obtain ⟨z, k, run₂, cost, out, keep, hz⟩ :=
    clearSlots12_runs J h.slots w (wp.trans (rows_union_assoc ..))
      (rows_disjoint_union_right.mpr ⟨h.separate, ofr⟩) metaSub baseSub closed incl
      ((reg 0).trans active) ((reg 2).trans nil)
  have headZ : z.reg (auxReg J 1) = Arena.front l.spine .nil :=
    keep.trans ((reg 1).trans (header.trans h.root))
  obtain ⟨t, run₃, done_, _⟩ :=
    sweepChain12_runs (rHead := auxReg J 1) (rNext := auxReg J 3) (rNil := auxReg J 2)
      (by simp) (by simp) (by simp) 2 z l.spine h.unique (out ▸ spineAt_union_left h.spine) headZ hz
  rw [out, clearedRows_union_disjoint mf h.keys.symm] at done_
  have run := Routine.seq_runs (auxReg J 9) run₁ (Routine.seq_runs (auxReg J 9) run₂ run₃)
  refine ⟨t, _, run.mono le_rfl ?_, done_, cf, h.reset, keys, proj, same, ?_⟩
  · have sz : w.size ≤ u.size := run₁.output_size
    have sz' := run₂.output_size
    change max u.size (max (w.size + 1) z.size) ≤ _
    omega
  · rw [h.keys, List.toFinset_card_of_nodup h.unique]; omega

end Clear

section Journal
open IntervalTree Sentinels.Symbolic PolyPage PrimaryChunkRB PrimaryChunkTree
open Kinetic.ChainTree

section Erase

variable (J : PhysJoinDelete M)
abbrev CatalogRegs := UpdateRegs J + 8
abbrev CatalogStore := PointerMachine.Store (CatalogRegs J) 12

def frontBank : Fin 8 ↪ Fin (CatalogRegs J) :=
  ⟨Fin.natAdd (UpdateRegs J), by intro i k e; simpa [Fin.ext_iff] using e⟩

abbrev lowReg (i : Fin (UpdateRegs J)) := Fin.castAdd 8 i

@[simp] theorem front_ne_low (i k) : frontBank J i ≠ lowReg J k := by
  intro e; have := congrArg Fin.val e; simp [frontBank, lowReg] at this; omega

@[simp] theorem low_ne_front (i k) : lowReg J k ≠ frontBank J i := (front_ne_low J i k).symm

abbrev bankReg (i : Fin J.regs) : Fin (UpdateRegs J) := Fin.castAdd 48 (Fin.castAdd 1 i)

@[simp] theorem bank_ne_edit (i k) : bankReg J i ≠ editBank J k := by
  intro e; have := congrArg Fin.val e
  simp [bankReg, editBank] at this; omega

@[simp] theorem reg_zero_nine : inputReg J 0 ≠ inputReg J 9 := by
  intro e; have := congrArg Fin.val e; simp [inputReg, port] at this

def eraseEntry : Script (CatalogRegs J) 12 :=
  let a := frontBank J
  let e := fun i => lowReg J (editBank J i)
  ops [.read (a 1) 7 (lowReg J (inputReg J 0)), .read (a 1) 8 (a 7),
    .read (a 7) 0 (lowReg J (inputReg J 9)), .read (a 7) 1 (e 0),
    .read (a 7) 3 (e 1), .read (a 7) 4 (e 2), .assignment (.copy (a 1) (e 11))]

def eraseStart : Routine (CatalogRegs J) 12 :=
  .seq (frontBank J 6) ((eraseEntry J).code (frontBank J 6))
    (RegisterMap.program unlink12 (frontBank J))

def commitChunk : Script (CatalogRegs J) 12 :=
  let a := frontBank J 7
  let e := fun i => lowReg J (editBank J i)
  ops [.write a 1 (e 0), .write a 3 (e 1), .write a 4 (e 2)]

def primaryErase12 : Routine (CatalogRegs J) 12 :=
  .seq (frontBank J 6) (eraseStart J)
    (.seq (frontBank J 6) ((eraseBlock12 J).bank 8) ((commitChunk J).code (frontBank J 6)))

/-- The erased cell's local neighborhood. In particular the reverse scan
spine has a real predecessor even when the removed cell is the tail. -/
structure Site (v : Slot j) (p : Point) (ticket : ℕ) (m ts : Rows 12) where
  header : ℕ
  anchor : ℕ
  cell : ℕ
  row : Fin 12 → Word
  base : Fin 12 → Word
  headLive : header ∈ m
  anchorLive : anchor ∈ m
  ticketRead : ts.lookup ticket = some base
  handle : base 7 = .ptr (v.handle p)
  owner : base 8 = .ptr v.addr
  scan : base 9 = .ptr cell
  read : m.lookup cell = some row
  before : neighbor m (row 2)
  after : neighbor m (row 1)
  apart : v.addr ≠ cell
  slot : ∃ w, v.Links m w

variable {v : Slot j} {p : Point} {ticket : ℕ} {m ts : Rows 12}
def Site.meta (x : Site v p ticket m ts) := unlinked m x.header x.anchor x.cell (x.row 2) (x.row 1)
def Site.cleaned (x : Site v p ticket m ts) := ts.insert ticket (markRow x.base .nil .nil .nil)

structure EntryRegs (v : Slot j) (p : Point) (ticket : ℕ) (u : CatalogStore J) : Prop where
  handle : u.base.reg (inputReg J 0) = .ptr (v.handle p)
  root : u.base.reg (inputReg J 9) = .ptr v.root
  rb : u.base.reg (editBank J 0) = v.rb
  first : u.base.reg (editBank J 1) = v.first
  last : u.base.reg (editBank J 2) = v.last
  width : u.base.reg (editBank J 3) = .scalar (rankBudget j)
  arg : u.base.reg (editBank J 11) = .ptr ticket
  dest : u.reg (frontBank J 7) = .ptr v.addr
  clean : ∀ i, u.base.reg (bankReg J i) = .nil ∨ u.base.reg (bankReg J i) = .ptr v.root ∨
    u.base.reg (bankReg J i) = .ptr (v.handle p)

theorem eraseStart_runs (u : CatalogStore J) (x : Site v p ticket m ts) {f : Rows 12}
    (eq : u.heap = m ∪ (ts ∪ f)) (sep : m.Disjoint (ts ∪ f)) (tf : ts.Disjoint f)
    (hd : u.reg (frontBank J 0) = .ptr x.header)
    (arg : u.reg (frontBank J 1) = .ptr ticket) (anchor : u.reg (frontBank J 2) = .ptr x.anchor)
    (width : u.base.reg (editBank J 3) = .scalar (rankBudget j))
    (nil : ∀ i, u.base.reg (bankReg J i) = .nil) :
    ∃ t, (eraseStart J).Runs u t 50 u.size ∧ EntryRegs J v p ticket t ∧
      t.heap = x.meta ∪ (x.cleaned ∪ f) ∧ x.meta.Disjoint (x.cleaned ∪ f) ∧ x.cleaned.Disjoint f ∧
      x.meta.keys = m.keys.erase x.cell ∧ x.cleaned.keys = ts.keys ∧
      Barrier.projectN 6 x.cleaned = Barrier.projectN 6 ts := by
  obtain ⟨_, r, rd, r0, r1, r3, r4, _⟩ := x.slot
  have read : u.heap.lookup v.addr = some r := by
    rw [eq, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  have hit := Finmap.mem_of_lookup_eq_some x.ticketRead
  have base : u.heap.lookup ticket = some x.base := by
    rw [eq, Finmap.lookup_union_right (fun h => sep _ h (Finmap.mem_union.mpr (.inl hit))),
      Finmap.lookup_union_left hit, x.ticketRead]
  let a := frontBank J
  let e := fun i => lowReg J (editBank J i)
  let y := ((((((u.put (lowReg J (inputReg J 0)) (.ptr (v.handle p))).put (a 7) (.ptr v.addr)).put
    (lowReg J (inputReg J 9)) (.ptr v.root)).put (e 0) v.rb).put (e 1) v.first).put (e 2) v.last).put
      (e 11) (.ptr ticket)
  have ev : (eraseEntry J).exec u = some y := by
    simp [eraseEntry, ops, Script.exec, Atom.exec, Assignment.eval, y, a, e, Store.put,
      arg, base, x.handle, x.owner, read, r0, r1, r3, r4]
  let d := RegisterMap.gather (frontBank J) y
  have desk (i) : d.reg i = if i = 7 then .ptr v.addr else u.reg (frontBank J i) := by
    change y.reg (frontBank J i) = _
    simp [y, e, a, Store.put, Function.update_apply]
  obtain ⟨w, run, heap, dis, tf', keys, tkKeys, _, proj, _, _, _, slot⟩ :=
    unlink12_runs d eq sep tf (by simp [desk, hd]) (by simp [desk, arg]) (by simp [desk, anchor])
      x.headLive x.anchorLive x.ticketRead x.scan x.read x.before x.after
  have step := RegisterMap.runs unlink12 (frontBank J) y.reg run
  unfold d at step
  rw [RegisterMap.store_gather] at step
  let t := RegisterMap.store (frontBank J) y.reg w
  have kept (i) : t.base.reg i = y.reg (lowReg J i) := RegisterMap.outside _ _ _ (fun k => front_ne_low J k i)
  have w3 : u.reg (lowReg J (editBank J 3)) = .scalar (rankBudget j) := width
  refine ⟨t, (Routine.seq_runs (a 6) ((eraseEntry J).sound (a 6) ev).1 step).mono ?_ (max_self _).le,
    ?_, heap, dis, tf', keys, tkKeys, proj⟩
  · simp only [eraseEntry, ops, Script.cost]; omega
  constructor
  · rw [kept]; simp [y, e, a, Store.put]
  · rw [kept]; simp [y, e, a, Store.put]
  · rw [kept]; simp [y, e, a, Store.put]
  · rw [kept]; simp [y, e, a, Store.put]
  · rw [kept]; simp [y, e, a, Store.put]
  · rw [kept]; simp [y, e, a, Store.put, w3]
  · rw [kept]; simp [y, e, a, Store.put]
  · exact (RegisterMap.inside _ _ _ 7).trans (slot.trans (by simp [desk]))
  · intro i
    rw [kept]
    have n : u.reg (lowReg J (bankReg J i)) = .nil := nil i
    by_cases r : bankReg J i = inputReg J 9
    · right; left; simp [y, e, a, r, Store.put]
    by_cases h : bankReg J i = inputReg J 0
    · right; right; simp [y, e, a, h, Store.put]
    left; simp [y, e, a, Store.put, r, h, n]


private theorem swapRows {a b : Rows 12} (h : a.Disjoint b) (f : Rows 12) :
    a ∪ (b ∪ f) = b ∪ (a ∪ f) := by rw [← rows_union_assoc, rows_union_comm h, rows_union_assoc]

private theorem eraseInput {a b c d f : Rows 12}
    (ma : a.Disjoint (b ∪ (c ∪ (d ∪ f)))) (mb : b.Disjoint (c ∪ (d ∪ f)))
    (mc : c.Disjoint (d ∪ f)) (md : d.Disjoint f) :
    a ∪ (b ∪ (c ∪ (d ∪ f))) = c ∪ (d ∪ (b ∪ (a ∪ f))) ∧
      c.Disjoint (d ∪ (b ∪ (a ∪ f))) ∧ d.Disjoint (b ∪ (a ∪ f)) ∧ b.Disjoint (a ∪ f) := by
  simp only [rows_disjoint_union_right] at ma mb mc ⊢
  refine ⟨?_, ⟨mc.1, rows_disjoint_comm mb.1, rows_disjoint_comm ma.2.1, mc.2⟩,
    ⟨rows_disjoint_comm mb.2.1, rows_disjoint_comm ma.2.2.1, md⟩, rows_disjoint_comm ma.1, mb.2.2⟩
  rw [swapRows mb.1, swapRows ma.2.1, swapRows mb.2.1, swapRows ma.2.2.1, swapRows ma.1]

private theorem eraseOutput {a b c d m f : Rows 12}
    (ma : a.Disjoint (b ∪ (c ∪ (d ∪ (m ∪ f))))) (mb : b.Disjoint (c ∪ (d ∪ (m ∪ f))))
    (dc : d.Disjoint (c ∪ (m ∪ f))) (cm : c.Disjoint (m ∪ f)) (mf : m.Disjoint f) :
    a ∪ (b ∪ (c ∪ (d ∪ (m ∪ f)))) = m ∪ (c ∪ (a ∪ (b ∪ (d ∪ f)))) ∧
    m.Disjoint (c ∪ (a ∪ (b ∪ (d ∪ f)))) ∧ c.Disjoint (a ∪ (b ∪ (d ∪ f))) ∧
    a.Disjoint (b ∪ (d ∪ f)) ∧ b.Disjoint (d ∪ f) ∧ d.Disjoint f := by
  simp only [rows_disjoint_union_right] at ma mb dc cm ⊢
  refine ⟨?_, ⟨rows_disjoint_comm cm.1, rows_disjoint_comm ma.2.2.2.1, rows_disjoint_comm mb.2.2.1,
    rows_disjoint_comm dc.2.1, mf⟩, ⟨rows_disjoint_comm ma.2.1, rows_disjoint_comm mb.1, rows_disjoint_comm dc.1,
    cm.2⟩, ⟨ma.1, ma.2.2.1, ma.2.2.2.2⟩, ⟨mb.2.1, mb.2.2.2⟩, dc.2.2⟩
  rw [swapRows dc.2.1, swapRows cm.1, swapRows mb.2.2.1, swapRows ma.2.2.2.1, swapRows mb.1, swapRows ma.2.1]

def committed (m : Rows 12) (v : Slot j) :=
  putField (putField (putField m v.addr 1 v.rb) v.addr 3 v.first) v.addr 4 v.last

theorem commitChunk_runs (u : CatalogStore J) {f : Rows 12}
    (eq : u.heap = m ∪ f) (dis : m.Disjoint f) (mem : v.addr ∈ m)
    (ptr : u.reg (frontBank J 7) = .ptr v.addr)
    (rb : (deskOf J u.base).reg 0 = v.rb) (first : (deskOf J u.base).reg 1 = v.first)
    (last : (deskOf J u.base).reg 2 = v.last) :
    ((commitChunk J).code (frontBank J 6)).Runs u ⟨u.reg, committed m v ∪ f⟩ 6 u.size ∧
      (committed m v).Disjoint f ∧ (committed m v).keys = m.keys := by
  obtain ⟨r, read⟩ := Finmap.mem_iff.mp mem
  have rd : u.heap.lookup v.addr = some r := by rw [eq, Finmap.lookup_union_left mem, read]
  have c : committed m v = m.insert v.addr
      (Function.update (Function.update (Function.update r 1 v.rb) 3 v.first) 4 v.last) := by
    simp [committed, putField, read, Finmap.insert_insert]
  change u.reg (lowReg J (editBank J 0)) = _ at rb
  change u.reg (lowReg J (editBank J 1)) = _ at first
  change u.reg (lowReg J (editBank J 2)) = _ at last
  have ev : (commitChunk J).exec u = some ⟨u.reg, committed m v ∪ f⟩ := by
    simp [commitChunk, ops, Script.exec, Atom.exec, ptr, rd, rb, first, last, Finmap.insert_insert, c]
    rw [eq, rows_insert_union (dis _ mem)]
  refine ⟨((commitChunk J).sound (frontBank J 6) ev).1, ?_, ?_⟩
  · rw [c]; exact rows_disjoint_insert_left dis (dis _ mem)
  · rw [c]; ext i; simp only [Finmap.mem_keys, Finmap.mem_insert]
    exact or_iff_right_of_imp (fun e => e.symm ▸ mem)

theorem EntryRegs.safe {u : CatalogStore J} (h : EntryRegs J v p ticket u)
    (block : Slot.Stored J b tk ts.keys v) (live : p ∈ v.live)
    {bases f : Rows 12} (eq : u.heap = v.blockRows ∪ f) (sep : v.blockRows.Disjoint f)
    (sub : ∀ i r, bases.lookup i = some r → f.lookup i = some r)
    (closed : Closed10 bases.keys bases) (inc : ts.keys ⊆ bases.keys) :
    CallSafe12 (R := J.regs) ((u.base (K := 8)).base (K := 48)) := by
  refine blockSafe block.1 eq sep sub closed (fun q m => inc (block.2.2.2.2 q m).2) ?_
  intro i k ptr
  change u.base.reg (bankReg J i) = .ptr k at ptr
  rcases h.clean i with nil | root | hand
  · rw [nil] at ptr; contradiction
  · obtain rfl := Word.ptr.inj (root.symm.trans ptr)
    obtain ⟨_, read, _⟩ := J.root_chain block.1
    simpa using Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read)
  · obtain rfl := Word.ptr.inj (hand.symm.trans ptr)
    simpa using (J.handle_mem block.1).1 p live

theorem ticketDir_frame {rt count pow hd state} (book : TicketRep12 ts b rt count pow hd state)
    {S : Finset Point} (dom : ∀ p ∈ S, p ∈ b.domain)
    {o f : Rows 12} (sep : o.Disjoint (ts ∪ f)) :
    DirStored10 (ticketDir b state.tkAddr) (Barrier.projectN 2 (o ∪ (ts ∪ f))) S := by
  have d := book.dirStored10 (S := S) (fun p m => dom p m)
  refine ⟨fun p hp => ?_, d.2⟩
  obtain ⟨r, rd, hx, hy⟩ := d.1 p hp
  have m := Finmap.mem_of_lookup_eq_some rd
  rw [Barrier.projectN_union, Barrier.projectN_union]
  have dis := Barrier.projectN_disjoint 2 sep
  rw [Barrier.projectN_union] at dis
  exact ⟨r, by rw [Finmap.lookup_union_right (fun h => dis _ h (Finmap.mem_union.mpr (.inl m))),
    Finmap.lookup_union_left m, rd], hx, hy⟩

end Erase


section MainErase
variable (J : PhysJoinDelete M)

def eraseInside {v : Slot j} {p ticket m ts} (x : Site v p ticket m ts) (rest : Rows 12) :=
  v.blockRows ∪ (v.chunkRows ∪ (x.cleaned ∪ (x.meta ∪ rest)))

private theorem eraseSafe {u : CatalogStore J} {v : Slot j} {p ticket m ts} (x : Site v p ticket m ts)
    (entry : EntryRegs J v p ticket u) (stored : Slot.Stored J b tk ts.keys v) (live : p ∈ v.live)
    {rest frame : Rows 12}
    (eq : u.heap = v.blockRows ∪ (v.chunkRows ∪ (x.cleaned ∪ (x.meta ∪ (rest ∪ frame)))))
    (sep : v.blockRows.Disjoint (v.chunkRows ∪ (x.cleaned ∪ (x.meta ∪ (rest ∪ frame)))))
    (ot : v.chunkRows.Disjoint (x.cleaned ∪ (x.meta ∪ (rest ∪ frame))))
    (tm : x.cleaned.Disjoint (x.meta ∪ (rest ∪ frame))) (mf : x.meta.Disjoint (rest ∪ frame))
    (rf : rest.Disjoint frame) (closed : Closed10 (eraseInside x rest).keys (eraseInside x rest)) :
    CallSafe12 (R := J.regs) ((u.base (K := 8)).base (K := 48)) := by
  refine ⟨eraseInside x rest, frame, ?_, ?_, ?_, closed⟩
  · change u.heap = _
    simp only [eq, eraseInside, rows_union_assoc]
  · simp only [rows_disjoint_union_right] at sep ot tm mf
    simp only [eraseInside, rows_disjoint_union_left]
    exact ⟨sep.2.2.2.2, ot.2.2.2, tm.2.2, mf.2, rf⟩
  · intro i k ptr
    rw [eraseInside, Finmap.keys_union]
    apply Finset.mem_union_left
    change u.base.reg (bankReg J i) = .ptr k at ptr
    rcases entry.clean i with nil | root | hand
    · rw [nil] at ptr; contradiction
    · obtain rfl := Word.ptr.inj (root.symm.trans ptr)
      obtain ⟨_, read, _⟩ := J.root_chain stored.1
      simpa using Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read)
    · obtain rfl := Word.ptr.inj (hand.symm.trans ptr)
      simpa using (J.handle_mem stored.1).1 p live

def eraseLimit (J : PhysJoinDelete M) (size weight : ℕ) (patch : Option Patch) :=
  size + J.C * (1 + weight) + 1 + erasePeak patch

/-- The target footprint is factored out from the other active slots. The
postcondition specifies every changed row and the physical named journal.
Any unreferenced external frame is preserved literally. -/
theorem primaryErase12_runs (u : CatalogStore J) {i cell} (z : Catalog.Frame.Erasure s i cell)
    (v : Slot j) {m rest frame : Rows 12} {rt count pow hd state}
    (book : TicketRep12 tickets b rt count pow hd state)
    (x : Site v cell.line (state.tkAddr (b.tag cell.line)) m tickets)
    (big : 256 ≤ j) (stored : Slot.Stored J b state.tkAddr tickets.keys v)
    (matchSlot : v.Matches s) (route : v.route = cell.slot) (live : cell.line ∈ v.live)
    (weight : v.weight ≤ s.epoch.count)
    (eq : u.heap = m ∪ (tickets ∪ (v.blockRows ∪ (v.chunkRows ∪ (rest ∪ frame)))))
    (sep : m.Disjoint (tickets ∪ (v.blockRows ∪ (v.chunkRows ∪ (rest ∪ frame)))))
    (tf : tickets.Disjoint (v.blockRows ∪ (v.chunkRows ∪ (rest ∪ frame))))
    (bo : v.blockRows.Disjoint (v.chunkRows ∪ (rest ∪ frame)))
    (ofr : v.chunkRows.Disjoint (rest ∪ frame)) (rf : rest.Disjoint frame)
    (closed : Closed10 (eraseInside x rest).keys (eraseInside x rest))
    (head : u.reg (frontBank J 0) = .ptr x.header)
    (arg : u.reg (frontBank J 1) = .ptr (state.tkAddr (b.tag cell.line)))
    (anchor : u.reg (frontBank J 2) = .ptr x.anchor)
    (width : u.base.reg (editBank J 3) = .scalar (rankBudget j))
    (nil : ∀ k, u.base.reg (bankReg J k) = .nil) :
    ∃ t, ∃ v' : Slot j, ∃ c work,
      (primaryErase12 J).Runs u t work (eraseLimit J u.size v.weight z.data.patch) ∧
      work + blockPotential J j v'.phi v'.live ≤
        blockPotential J j v.phi v.live + (deleteRate + J.C + 90) * (j+1) ∧
      t.heap = committed x.meta v' ∪ (x.cleaned ∪ (c ∪ (v'.chunkRows ∪ (v'.blockRows ∪ (rest ∪ frame))))) ∧
      (committed x.meta v').Disjoint (x.cleaned ∪ (c ∪ (v'.chunkRows ∪ (v'.blockRows ∪ (rest ∪ frame))))) ∧
      x.cleaned.Disjoint (c ∪ (v'.chunkRows ∪ (v'.blockRows ∪ (rest ∪ frame)))) ∧
      c.Disjoint (v'.chunkRows ∪ (v'.blockRows ∪ (rest ∪ frame))) ∧
      v'.chunkRows.Disjoint (v'.blockRows ∪ (rest ∪ frame)) ∧ v'.blockRows.Disjoint (rest ∪ frame) ∧
      (committed x.meta v').keys = m.keys.erase x.cell ∧
      TicketRep12 x.cleaned b rt count pow hd state ∧ Slot.Stored J b state.tkAddr x.cleaned.keys v' ∧
      v'.addr = v.addr ∧ v'.route = v.route ∧ v'.root = v.root ∧ v'.handle = v.handle ∧
      v'.weight = v.weight ∧ v'.hist ⊆ v.hist ∧ v'.live = (z.after.epoch.head.blocks.get cell.slot).lines ∧
      v'.chunks = content ((z.data.patch.map Patch.tree).getD (s.chunks.get cell.slot)) ∧
      Calls12 state.tkAddr b x.cleaned c (deskOf J t.base)
        ((z.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) ∧ c.keys.card = eraseRows z.data.patch := by
  obtain ⟨a, start, entry, heap, mf, tf', keys, tkKeys, proj⟩ :=
    eraseStart_runs J u x eq sep tf head arg anchor width nil
  have book' := book.updateExtra tkKeys proj
  obtain ⟨perm, sep', ot, tm⟩ := eraseInput mf tf' bo ofr
  have mf' := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp
    (rows_disjoint_union_right.mp mf).2).2).2
  have safe := eraseSafe J x entry stored live (heap.trans perm) sep' ot tm mf' rf closed
  have dir := ticketDir_frame book' (S := v.hist) (fun q h => (stored.2.2.2.2 q h).1) ot
  have stored' : Slot.Stored J b state.tkAddr x.cleaned.keys v := tkKeys.symm ▸ stored
  obtain ⟨lines, _, chunks⟩ := matchSlot
  rw [route] at lines chunks
  have valid : Represents (s.chunks.get cell.slot) v.live (rankBudget j) := by
    rw [lines]; exact s.valid cell.slot
  have cap := (Finset.card_le_card (J.live_sub_hist stored.1)).trans
    ((J.hist_le_weight stored.1).trans (weight.trans s.epoch.capacity))
  obtain ⟨w, v', c, k, del, price, out, dc, do', db, storedAfter, addr, route', root, handle, wt, sub, lines',
    chunks', _, rb, first, last, _, calls, card⟩ :=
    eraseBlock12_runs J a.base v (s.chunks.get cell.slot) s.fresh big cap live valid chunks stored'
      (heap.trans perm) sep' ot tm safe dir book'.closed6 (ticketPoints12 book') entry.root entry.handle
      entry.rb entry.first entry.last entry.width entry.arg
  have patch := (erasure_journal_eq z b).1
  rw [← lines] at patch
  rw [← patch] at del chunks' calls card
  have name := (erasure_journal_eq z b).2
  rw [← (erasure_journal_eq z b).1] at name
  rw [name] at calls
  have bank := Routine.bank_runs _ (a.extra (K := 8)) del
  rw [PointerMachine.Store.extend_base] at bank
  let y := w.extend (a.extra (K := 8))
  have dest : y.reg (frontBank J 7) = .ptr v'.addr := by
    rw [addr, ← entry.dest]; simp [y, Store.extend, Store.extra, frontBank]
  obtain ⟨reorder, dis, dt, ca, cb, cf⟩ := eraseOutput dc do' db tm mf'
  have has : v'.addr ∈ x.meta := by
    obtain ⟨_, _, rd, _⟩ := x.slot
    rw [addr, ← Finmap.mem_keys, keys]
    exact Finset.mem_erase.mpr ⟨x.apart, Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)⟩
  have base : y.base = w := PointerMachine.Store.base_extend ..
  obtain ⟨finish, newDis, newKeys⟩ := commitChunk_runs J y (out.trans reorder) dis has dest
    (base.symm ▸ rb) (base.symm ▸ first) (base.symm ▸ last)
  have run := Routine.seq_runs (frontBank J 6) start (Routine.seq_runs (frontBank J 6) bank finish)
  have result : v'.live = (z.after.epoch.head.blocks.get cell.slot).lines := by
    rw [z.blocks, ite_eq_left rfl, lines', lines]
  refine ⟨_, v', c, _, run.mono le_rfl ?_, ?_, rfl, newDis, dt, ca, cb, cf, newKeys.trans keys, book',
    storedAfter, addr, route', root, handle, wt, sub, result, chunks', ?_, card⟩
  · have size := start.output_size
    have size' : a.base.size = a.size := rfl
    have count' : (v.chunkRows ∪ (x.cleaned ∪ (x.meta ∪ (rest ∪ frame)))).keys.card ≤ a.size := by
      unfold Store.size; rw [heap, perm, rows_union_card sep']; omega
    have ysize : y.size ≤ _ := bank.output_size
    unfold eraseLimit
    omega
  · rw [Nat.add_mul (deleteRate + J.C) 90]
    rw [Nat.add_mul (deleteRate + J.C) 25] at price
    omega
  · change Calls12 _ _ _ _ (RegisterMap.gather (editBank J) (PointerMachine.Store.mk
      (y.base (K := 8)).reg _)) _
    obtain ⟨⟨order, pool⟩, ⟨ids, chain⟩⟩ := calls
    rw [base]
    exact ⟨⟨order, pool⟩, ⟨ids, chain⟩⟩
end MainErase


section Add

variable (J : PhysJoinDelete M)

/-- The low bank is the balanced join/packing machine. The three high
banks hold the scan inputs, the rank cursor and the owner walk. -/
abbrev AddRegs := RankRegs J + 24
abbrev AddStore := PointerMachine.Store (AddRegs J) 12
def ctl (i : Fin 24) : Fin (AddRegs J) := Fin.natAdd (RankRegs J) i
def edit (i : Fin 48) : Fin (AddRegs J) := Fin.castAdd 24 (rankBank J i)
def joint (i : Fin 8) : Fin (AddRegs J) := Fin.castAdd 24 (rankSide J i)
def seedMap : Fin (UpdateRegs J) ↪ Fin (AddRegs J) where
  toFun i := ⟨if i.val < J.regs+1 then i.val else i.val+8, by
    have := i.isLt
    unfold UpdateRegs at this
    unfold AddRegs RankRegs PairRegs
    split <;> omega⟩
  inj' := by
    intro i k e
    apply Fin.ext
    have h := congrArg Fin.val e
    dsimp only at h
    split_ifs at h <;> omega

def scanMap : Fin 8 ↪ Fin (AddRegs J) :=
  ⟨fun i => ctl J (Fin.castAdd 16 i), by intro i k e; simpa [ctl, Fin.ext_iff] using e⟩
def planMap : Fin 8 ↪ Fin (AddRegs J) :=
  ⟨fun i => ctl J (Fin.natAdd 8 (Fin.castAdd 8 i)), by intro i k e; simpa [ctl, Fin.ext_iff] using e⟩
def ownerMap : Fin 8 ↪ Fin (AddRegs J) :=
  ⟨fun i => ctl J (Fin.natAdd 16 i), by intro i k e; simpa [ctl, Fin.ext_iff] using e⟩

def addPrepare : Script (AddRegs J) 12 :=
  let a := ctl J
  ops [.assignment (.copy (seedMap J (inputReg J 8)) (a 6)),
    .assignment (.copy (seedMap J (inputReg J 9)) (joint J 6)),
    .read (a 0) 2 (a 8), .assignment (.copy (a 8) (a 11)),
    .assignment (.constant 1 (a 10)), .assignment (.constant 0 (a 12)),
    .assignment (.constant 1 (a 22)), .assignment (.constant 0 (a 23))]

def ownerPrepare : Script (AddRegs J) 12 :=
  let a := ctl J
  ops [.assignment (.copy (a 5) (a 16)), .assignment (.copy (a 7) (a 17)),
    .assignment (.copy (a 12) (a 18)), .assignment (.clear (a 19))]

def planAdd12 : Routine (AddRegs J) 12 :=
  let r := ctl J 15
  .seq r ((addPrepare J).code r)
    (.seq r (Barrier.allocReg (ctl J 7))
      (.seq r (RegisterMap.program link12 (scanMap J))
        (.seq r (RegisterMap.program planRanks12 (planMap J))
          (.seq r ((ownerPrepare J).code r) (RegisterMap.program moveOwners12 (ownerMap J))))))

/-- Insert a temporary queue head for the incoming block and empty one
bucket. All members of this bucket have the same historical weight. -/
def queueWrite : Script (AddRegs J) 12 :=
  let a := ctl J
  let e := edit J
  ops [.read (a 11) 0 (a 14), .write (a 11) 0 (e 4), .write (a 11) 1 (a 23),
    .read (a 11) 2 (a 11), .write (e 20) 0 (joint J 6), .write (e 20) 1 (e 0),
    .write (e 20) 3 (e 1), .write (e 20) 4 (e 2), .write (e 20) 5 (a 22), .write (e 20) 11 (a 14),
    .assignment (.copy (e 20) (joint J 7)), .assignment (.clear (joint J 1)),
    .assignment (.clear (e 6)), .assignment (.clear (e 7)),
    .assignment (.arithmetic .mul (a 22) (a 9) (a 22))]

def enqueue12 : Routine (AddRegs J) 12 :=
  .seq (ctl J 15) (Barrier.allocReg (edit J 20)) ((queueWrite J).code (ctl J 15))

def carryStep12 : Routine (AddRegs J) 12 :=
  .seq (ctl J 15) (enqueue12 J) ((promote12 J).bank 24)

def carryRanks12 : Routine (AddRegs J) 12 :=
  .repeatUntil (.equal (ctl J 11) (ctl J 8)) (ctl J 15) (carryStep12 J)

/-- Find the first surviving descriptor, skipping empty higher ranks.
Register 3 is the last allocated bucket, so the walk never steps onto
the independent descriptor/scan portion of field 2. -/
def suffixStart : Script (AddRegs J) 12 :=
  ops [.assignment (.copy (ctl J 8) (ctl J 15)), .read (ctl J 8) 0 (ctl J 14)]
def suffixNext : Script (AddRegs J) 12 :=
  ops [.read (ctl J 15) 2 (ctl J 15), .read (ctl J 15) 0 (ctl J 14)]
def suffixExit : Script (AddRegs J) 12 :=
  ops [.assignment (.clear (ctl J 15))]
def suffixStep : Routine (AddRegs J) 12 :=
  let a := ctl J
  let stop := (suffixExit J).code (a 6)
  .branch (.equal (a 14) (a 6))
    (.branch (.equal (a 15) (a 3)) stop ((suffixNext J).code (a 6))) stop
def findSuffix12 : Routine (AddRegs J) 12 :=
  .seq (ctl J 6) ((suffixStart J).code (ctl J 6))
    (.repeatUntil (.equal (ctl J 15) (ctl J 6)) (ctl J 6) (suffixStep J))

def anchorLast : Script (AddRegs J) 12 :=
  ops [.read (ctl J 0) 1 (ctl J 15), .assignment (.copy (ctl J 7) (ctl J 2))]
def anchorMore : Script (AddRegs J) 12 := ops [.assignment (.copy (ctl J 14) (ctl J 15))]
def linkSlot : Script (AddRegs J) 12 :=
  let a := ctl J
  let e := edit J
  ops [.read (a 8) 0 (a 5), .write (a 7) 0 (joint J 6), .write (a 7) 1 (e 0), .write (a 7) 2 (a 15),
    .write (a 7) 3 (e 1), .write (a 7) 4 (e 2), .write (a 7) 5 (a 22), .write (a 7) 6 (a 12),
    .write (a 7) 7 (a 14), .write (a 7) 8 (a 5), .write (a 7) 11 (a 5), .write (a 8) 0 (a 7),
    .write (a 8) 1 (a 13), .write (a 0) 3 (a 7), .write (a 3) 2 (a 7)]

def installSlot12 : Routine (AddRegs J) 12 :=
  let r := ctl J 6
  .seq r (findSuffix12 J)
    (.seq r (.branch (.equal (ctl J 14) r) ((anchorLast J).code r) ((anchorMore J).code r))
      ((linkSlot J).code r))

/-- Inputs in ctl 0,1,2,3,9 are header, ticket, predecessor of the
reverse scan, last bucket and degree. The J input register 0 holds the
same ticket. Edit register 3 carries the packing width. -/
def primaryAdd12 : Routine (AddRegs J) 12 :=
  let r := ctl J 15
  .seq r (RegisterMap.program (seedBlock12 J) (seedMap J))
    (.seq r (planAdd12 J) (.seq r (carryRanks12 J) (installSlot12 J)))


@[simp] theorem ctl_eq {i k} : ctl J i = ctl J k ↔ i = k := by simp [ctl, Fin.ext_iff]
@[simp] theorem edit_eq {i k} : edit J i = edit J k ↔ i = k := by simp [edit]
@[simp] theorem joint_eq {i k} : joint J i = joint J k ↔ i = k := by simp [joint, rankSide]
@[simp] theorem edit_ne_ctl (i k) : edit J i ≠ ctl J k := by
  intro e; have := congrArg Fin.val e; simp [edit, ctl] at this; omega
@[simp] theorem ctl_ne_edit (i k) : ctl J i ≠ edit J k := (edit_ne_ctl J k i).symm
@[simp] theorem joint_ne_ctl (i k) : joint J i ≠ ctl J k := by
  intro e; have := congrArg Fin.val e; simp [joint, ctl] at this; omega
@[simp] theorem ctl_ne_joint (i k) : ctl J i ≠ joint J k := (joint_ne_ctl J k i).symm
@[simp] theorem joint_ne_edit (i k) : joint J i ≠ edit J k := by simp [joint, edit]
@[simp] theorem edit_ne_joint (i k) : edit J i ≠ joint J k := (joint_ne_edit J k i).symm

def clearBucket (r : Fin 12 → Word) :=
  Function.update (Function.update r 0 .nil) 1 (.scalar 0)

def incoming (u : AddStore J) (peer : Word) : Fin 12 → Word :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _ => .nil) 0 (u.reg (joint J 6))) 1 (u.reg (edit J 0))) 3 (u.reg (edit J 1))) 4
    (u.reg (edit J 2))) 5 (u.reg (ctl J 22))) 11 peer

def scratchAddr (u : AddStore J) := u.heap.keys.sup Nat.succ

theorem enqueue12_runs (u : AddStore J) {i r} {w g : ℕ}
    (ptr : u.reg (ctl J 11) = .ptr i) (rd : u.heap.lookup i = some r)
    (nil : u.reg (edit J 4) = .nil) (zero : u.reg (ctl J 23) = .scalar 0)
    (weight : u.reg (ctl J 22) = .scalar w) (deg : u.reg (ctl J 9) = .scalar g) :
    let cell := scratchAddr J u
    ∃ t, (enqueue12 J).Runs u t 32 (u.size + 1) ∧
      t.heap = (u.heap.insert i (clearBucket r)).insert cell (incoming J u (r 0)) ∧
      t.reg (ctl J 11) = r 2 ∧ t.reg (ctl J 22) = .scalar ((w*g : ℕ) : ℝ) ∧
      t.reg (joint J 7) = .ptr cell ∧ t.reg (joint J 1) = .nil ∧
      t.reg (edit J 20) = .ptr cell ∧ t.reg (edit J 6) = .nil ∧ t.reg (edit J 7) = .nil ∧
      (∀ k, k ≠ 6 → k ≠ 7 → k ≠ 20 → t.reg (edit J k) = u.reg (edit J k)) ∧
      (∀ k, k ≠ 11 → k ≠ 14 → k ≠ 22 → t.reg (ctl J k) = u.reg (ctl J k)) := by
  intro cell
  have ne : i ≠ cell := fun e =>
    fresh_notMem u.heap (show cell ∈ u.heap.keys by rw [← e]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  let x : AddStore J := ⟨Function.update u.reg (edit J 20) (.ptr cell), u.heap.insert cell (fun _ => .nil)⟩
  let reg := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update x.reg (ctl J 14) (r 0)) (ctl J 11) (r 2))
    (joint J 7) (.ptr cell)) (joint J 1) .nil) (edit J 6) .nil) (edit J 7) .nil)
    (ctl J 22) (.scalar ((w*g : ℕ) : ℝ))
  let t : AddStore J := ⟨reg, (u.heap.insert i (clearBucket r)).insert cell (incoming J u (r 0))⟩
  have ev : (queueWrite J).exec x = some t := by
    have comm (row : Fin 12 → Word) : (u.heap.insert cell (fun _ => .nil)).insert i row =
        (u.heap.insert i row).insert cell (fun _ => .nil) := by
      apply Finmap.ext_lookup; intro j
      by_cases h : j = cell
      · subst j; rw [Finmap.lookup_insert_of_ne _ ne.symm, Finmap.lookup_insert, Finmap.lookup_insert]
      by_cases k : j = i
      · subst j; rw [Finmap.lookup_insert_of_ne _ ne, Finmap.lookup_insert, Finmap.lookup_insert]
      rw [Finmap.lookup_insert_of_ne _ k, Finmap.lookup_insert_of_ne _ h, Finmap.lookup_insert_of_ne _ h,
        Finmap.lookup_insert_of_ne _ k]
    simp [queueWrite, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, x, t, reg,
      Store.put, ptr, nil, weight, deg, zero, clearBucket, incoming, Finmap.lookup_insert_of_ne _ ne,
      rd, Finmap.insert_insert, comm (Function.update (Function.update r 0 .nil) 1 (.scalar 0))]
  have run := Routine.seq_runs (ctl J 15) (Barrier.allocReg_runs u (edit J 20))
    ((queueWrite J).sound (ctl J 15) ev).1
  have size : x.size ≤ u.size + 1 := (Barrier.allocReg_runs u (edit J 20)).output_size
  refine ⟨t, run.mono (by simp [queueWrite, ops, Script.cost]) (max_le le_rfl size), rfl, ?_⟩
  simp [t, reg, x, Function.update_apply]
  constructor <;> intros <;> split_ifs <;> rfl


theorem mapLow (u : AddStore J) (m : Fin 8 ↪ Fin (AddRegs J))
    (high : ∀ i, ∃ k, m i = ctl J k) (t : Desk) :
    (RegisterMap.store m u.reg t).base.reg = u.base.reg := by
  funext i
  apply RegisterMap.outside
  intro j
  obtain ⟨k, e⟩ := high j
  rw [e]
  intro h
  have := congrArg Fin.val h
  simp [ctl] at this
  omega

private theorem ctlStore {m : Fin 8 ↪ Fin (AddRegs J)} {u : AddStore J} {t : Desk} {i : Fin 24}
    (n : ∀ k, m k ≠ ctl J i) :
    (RegisterMap.store m u.reg t).reg (ctl J i) = u.reg (ctl J i) := RegisterMap.outside _ _ _ n

private theorem scanHi (i) : ∃ k, scanMap J i = ctl J k := ⟨_, rfl⟩
private theorem planHi (i) : ∃ k, planMap J i = ctl J k := ⟨_, rfl⟩
private theorem ownerHi (i) : ∃ k, ownerMap J i = ctl J k := ⟨_, rfl⟩

/-- Metadata after reserving a destination slot and prepending a scan cell. -/
def cellAddr (u : AddStore J) :=
  (u.heap.insert (scratchAddr J u) (fun _ => .nil)).keys.sup Nat.succ

def reserved (u : AddStore J) (m : Rows 12) (header anchor ticket : ℕ) (next : Word) :=
  linked (m.insert (scratchAddr J u) (fun _ => .nil)) header anchor ticket (cellAddr J u) next

def marked (u : AddStore J) (ts : Rows 12) (ticket : ℕ) (r : Fin 12 → Word) :=
  ts.insert ticket (markRow r (u.reg (seedMap J (inputReg J 8))) (.ptr (scratchAddr J u)) (.ptr (cellAddr J u)))

structure PlanRegs (u t : AddStore J) (first stop n size : ℕ) : Prop where
  header : t.reg (ctl J 0) = u.reg (ctl J 0)
  ancestor : t.reg (ctl J 2) = u.reg (ctl J 2)
  last : t.reg (ctl J 3) = u.reg (ctl J 3)
  nil : t.reg (ctl J 6) = .nil
  slot : t.reg (ctl J 7) = .ptr (scratchAddr J u)
  stopPtr : t.reg (ctl J 8) = .ptr stop
  degree : t.reg (ctl J 9) = u.reg (ctl J 9)
  cursor : t.reg (ctl J 11) = .ptr first
  rank : t.reg (ctl J 12) = .scalar n
  count : t.reg (ctl J 13) = .scalar size
  weight : t.reg (ctl J 22) = .scalar 1
  zero : t.reg (ctl J 23) = .scalar 0
  root : t.reg (joint J 6) = u.reg (seedMap J (inputReg J 9))
  saved : ∀ i, t.reg (edit J i) = u.reg (edit J i)

theorem planAdd12_runs (u : AddStore J) {m ts frame : Rows 12}
    {header anchor ticket first stop g size : ℕ} {r row} {ids moved : List ℕ} {ts' : Rows 12}
    (eq : u.heap = m ∪ (ts ∪ frame)) (sep : m.Disjoint (ts ∪ frame)) (tf : ts.Disjoint frame)
    (hd : u.reg (ctl J 0) = .ptr header) (arg : u.reg (ctl J 1) = .ptr ticket)
    (endPtr : u.reg (ctl J 2) = .ptr anchor) (deg : u.reg (ctl J 9) = .scalar g)
    (headRead : m.lookup header = some row) (firstPtr : row 2 = .ptr first) (am : anchor ∈ m)
    (read : ts.lookup ticket = some r) (next : neighbor m (row 0))
    (plan : RankPrefix (reserved J u m header anchor ticket (row 0) ∪ (marked J u ts ticket r ∪ frame))
      g first ids stop size)
    (move : OwnerPrefix (reserved J u m header anchor ticket (row 0)) ids.length (scratchAddr J u)
      (marked J u ts ticket r) (row 0) moved ts') :
    let n := reserved J u m header anchor ticket (row 0)
    ∃ t, (planAdd12 J).Runs u t (11 * ids.length + 16 * moved.length + 80) (u.size + 2) ∧
      t.heap = ts' ∪ (n ∪ frame) ∧ ts'.Disjoint (n ∪ frame) ∧ n.Disjoint frame ∧
      n.keys = insert (cellAddr J u) (insert (scratchAddr J u) m.keys) ∧
      ts'.keys = ts.keys ∧ Barrier.projectN 6 ts' = Barrier.projectN 6 ts ∧
      PlanRegs J u t first stop ids.length size := by
  intro n
  let a := ctl J
  let y := (((((((u.put (a 6) (u.reg (seedMap J (inputReg J 8)))).put (joint J 6)
    (u.reg (seedMap J (inputReg J 9)))).put (a 8) (.ptr first)).put (a 11) (.ptr first)).put
    (a 10) (.scalar 1)).put (a 12) (.scalar 0)).put (a 22) (.scalar 1)).put (a 23) (.scalar 0)
  have hr : u.heap.lookup header = some row := by
    rw [eq, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some headRead), headRead]
  have ev : (addPrepare J).exec u = some y := by
    have ne : seedMap J (inputReg J 9) ≠ ctl J 6 := by
      intro e; have := congrArg Fin.val e
      simp [seedMap, ctl, inputReg, port, RankRegs, PairRegs] at this
      split_ifs at this <;> omega
    simp [addPrepare, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, y, a, hd, hr, firstPtr, ne]
  let dest := scratchAddr J u
  let v : AddStore J := ⟨Function.update y.reg (a 7) (.ptr dest), u.heap.insert dest (fun _ => .nil)⟩
  have alloc : (Barrier.allocReg (a 7)).Runs y v 1 (u.size+1) := Barrier.allocReg_runs y _
  have fresh : dest ∉ u.heap := Finmap.mem_keys.not.mp (fresh_notMem _)
  rw [eq] at fresh
  have nm : dest ∉ m := fun h => fresh (Finmap.mem_union.mpr (.inl h))
  have nf : dest ∉ ts ∪ frame := fun h => fresh (Finmap.mem_union.mpr (.inr h))
  have ne : header ≠ dest := fun e => nm (e ▸ Finmap.mem_of_lookup_eq_some headRead)
  let m' := m.insert dest (fun _ => Word.nil)
  have start : v.heap = m' ∪ (ts ∪ frame) := by
    change u.heap.insert dest _ = _
    rw [eq, rows_insert_union nf]
  have nxt : neighbor m' (row 0) := next.imp_right fun ⟨i, mi, e⟩ =>
    ⟨i, Finmap.mem_insert.mpr (.inr mi), e⟩
  let d := RegisterMap.gather (scanMap J) v
  have dg (i) : d.reg i = v.reg (ctl J (Fin.castAdd 16 i)) := rfl
  have reg (i : Fin 24) : v.reg (ctl J i) = if i = 7 then .ptr dest else if i = 23 then .scalar 0
      else if i = 22 then .scalar 1 else if i = 12 then .scalar 0 else if i = 10 then .scalar 1
      else if i = 11 then .ptr first else if i = 8 then .ptr first
      else if i = 6 then u.reg (seedMap J (inputReg J 8)) else u.reg (ctl J i) := by
    simp [v, y, a, Store.put, Function.update_apply]
  have d6 : d.reg 6 = u.reg (seedMap J (inputReg J 8)) := by change v.reg (ctl J 6) = _; simp [reg]
  have d7 : d.reg 7 = .ptr dest := by change v.reg (ctl J 7) = _; simp [reg]
  obtain ⟨w, link, wh, wd, wf, wk, wt, _, proj, _, w0, _, w2, w3, w7, w5, w6⟩ :=
    link12_runs d start (rows_disjoint_insert_left sep nf) tf
      (show d.reg 0 = .ptr header by change v.reg (ctl J 0) = _; simp [reg, hd])
      (show d.reg 1 = .ptr ticket by change v.reg (ctl J 1) = _; simp [reg, arg])
      (show d.reg 2 = .ptr anchor by change v.reg (ctl J 2) = _; simp [reg, endPtr])
      ((Finmap.lookup_insert_of_ne _ ne).trans headRead) (Finmap.mem_insert.mpr (.inr am)) read nxt
  rw [d6, d7] at wh wd wf wt proj
  let marked' := marked J u ts ticket r
  change w.heap = n ∪ (marked' ∪ frame) at wh
  change n.Disjoint (marked' ∪ frame) at wd
  change marked'.Disjoint frame at wf
  let x := RegisterMap.store (scanMap J) v.reg w
  have xl : ∀ i, x.reg (scanMap J i) = w.reg i := fun _ => RegisterMap.inside ..
  have xh (i : Fin 24) (hi : 8 ≤ i.val) : x.reg (ctl J i) = v.reg (ctl J i) := by
    apply ctlStore
    intro k; simp [scanMap, ctl, Fin.ext_iff]; omega
  let p := RegisterMap.gather (planMap J) x
  obtain ⟨q, search, heap, stopEq, rank, count, keep⟩ :=
    planRanks12_runs plan p wh
      (by change x.reg (ctl J 8) = _; rw [xh _ (by decide)]; simp [reg])
      (by change x.reg (ctl J 9) = _; rw [xh _ (by decide)]; simp [reg, deg])
      (by change x.reg (ctl J 10) = _; rw [xh _ (by decide)]; simp [reg]) (k := 0)
      (by change x.reg (ctl J 12) = _; rw [xh _ (by decide)]; simp [reg])
  rw [Nat.zero_add] at rank
  let z := RegisterMap.store (planMap J) x.reg q
  have zl : ∀ i, z.reg (planMap J i) = q.reg i := fun _ => RegisterMap.inside ..
  have zh (i : Fin 24) (hi : i.val < 8 ∨ 16 ≤ i.val) : z.reg (ctl J i) = x.reg (ctl J i) := by
    apply ctlStore
    intro k; simp [planMap, ctl, Fin.ext_iff]; omega
  have z5 : z.reg (ctl J 5) = row 0 := (zh 5 (by decide)).trans ((xl 5).trans w5)
  have z7 : z.reg (ctl J 7) = .ptr dest := (zh 7 (by decide)).trans ((xl 7).trans (w7.trans d7))
  have z12 : z.reg (ctl J 12) = .scalar ids.length := (zl 4).trans rank
  let l := (((z.put (a 16) (row 0)).put (a 17) (.ptr dest)).put (a 18) (.scalar ids.length)).put (a 19) .nil
  have ev' : (ownerPrepare J).exec z = some l := by
    simp [ownerPrepare, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, a, l, z5, z7, z12]
  have pre : l.heap = marked' ∪ (n ∪ frame) := heap.trans (swapRows (rows_disjoint_union_right.mp wd).1 _)
  have dis := rows_disjoint_union_right.mpr ⟨rows_disjoint_comm (rows_disjoint_union_right.mp wd).1, wf⟩
  let r' := RegisterMap.gather (ownerMap J) l
  obtain ⟨last, owners, out, sep', _, saved⟩ := moveOwners12_runs move r' pre dis
    (by change l.reg (ctl J 16) = _; simp [l, a, Store.put])
    (by change l.reg (ctl J 17) = _; simp [l, a, Store.put, dest])
    (by change l.reg (ctl J 18) = _; simp [l, a, Store.put])
    (by change l.reg (ctl J 19) = _; simp [l, a, Store.put])
  let t := RegisterMap.store (ownerMap J) l.reg last
  have th (i : Fin 24) (hi : i.val < 16) : t.reg (ctl J i) = z.reg (ctl J i) := by
    have h : t.reg (ctl J i) = l.reg (ctl J i) := by
      apply ctlStore
      intro k; simp [ownerMap, ctl, Fin.ext_iff]; omega
    rw [h]
    simp [l, a, Store.put, show i ≠ 16 by omega, show i ≠ 17 by omega,
      show i ≠ 18 by omega, show i ≠ 19 by omega]
  have s1 := RegisterMap.runs link12 (scanMap J) v.reg link
  have s2 := RegisterMap.runs planRanks12 (planMap J) x.reg search
  have s3 := RegisterMap.runs moveOwners12 (ownerMap J) l.reg owners
  unfold d at s1; unfold p at s2; unfold r' at s3
  rw [RegisterMap.store_gather] at s1 s2 s3
  have run := Routine.seq_runs (a 15) ((addPrepare J).sound (a 15) ev).1 (Routine.seq_runs (a 15) alloc
    (Routine.seq_runs (a 15) s1 (Routine.seq_runs (a 15) s2
      (Routine.seq_runs (a 15) ((ownerPrepare J).sound (a 15) ev').1 s3))))
  refine ⟨t, run.mono ?_ ?_, out, sep', (rows_disjoint_union_right.mp wd).2, ?_,
    move.effects.1.trans wt, move.effects.2.1.trans proj, ?_⟩
  · simp only [addPrepare, ownerPrepare, ops, Script.cost]; omega
  · have h1 : d.size ≤ u.size + 1 := alloc.output_size
    have h2 : p.size ≤ d.size + 1 := link.output_size
    have h3 : z.size ≤ p.size := search.output_size
    have h4 : r'.size = z.size := rfl
    change max u.size (max (u.size+1) (max (d.size+1) (max p.size (max z.size r'.size)))) ≤ _
    omega
  · have mk : m'.keys = insert dest m.keys := by ext; simp [m', Finmap.mem_keys]
    exact wk.trans (congrArg (insert (cellAddr J u)) mk)
  · have low : t.base.reg = v.base.reg := by
      rw [show t.base.reg = l.base.reg from mapLow J l _ (ownerHi J) last]
      have same : l.base.reg = z.base.reg := by
        funext i; have ne (k) : Fin.castAdd 24 i ≠ ctl J k := by
          intro e; have := congrArg Fin.val e; simp [ctl] at this; omega
        simp [l, Store.base, a, Store.put, ne]
      rw [same, show z.base.reg = x.base.reg from mapLow J x _ (planHi J) q]
      exact mapLow J v _ (scanHi J) w
    have top (i : Fin 8) (hi : 6 ≤ i.val) : t.reg (ownerMap J i) = v.reg (ownerMap J i) := by
      change RegisterMap.words (ownerMap J) l.reg last.reg _ = _
      rw [RegisterMap.inside, saved i (by omega) (by omega) (by omega)]
      change l.reg (ctl J (Fin.natAdd 16 i)) = _
      have same : l.reg (ctl J (Fin.natAdd 16 i)) = z.reg (ctl J (Fin.natAdd 16 i)) := by
        fin_cases i <;> first | exact False.elim (by revert hi; decide) | simp [l, a, Store.put, Fin.ext_iff, ctl]
      rw [same, zh _ (by simp), xh _ (by simp; omega)]; rfl
    constructor
    · rw [th _ (by decide), zh _ (by decide), show x.reg (ctl J 0) = w.reg 0 from xl 0, w0]
      change v.reg (ctl J 0) = _; simp [reg]
    · rw [th _ (by decide), zh _ (by decide), show x.reg (ctl J 2) = w.reg 2 from xl 2, w2]
      change v.reg (ctl J 2) = _; simp [reg]
    · rw [th _ (by decide), zh _ (by decide), show x.reg (ctl J 3) = w.reg 3 from xl 3]
      exact by simp [show w.reg 3 = d.reg 3 from w3, dg, show (Fin.castAdd 16 (3 : Fin 8)) = 3 from rfl, reg]
    · exact (th 6 (by decide)).trans ((zh 6 (by decide)).trans ((xl 6).trans w6))
    · exact (th 7 (by decide)).trans z7
    · exact (th 8 (by decide)).trans ((zl 0).trans stopEq)
    · rw [th _ (by decide), show z.reg (ctl J 9) = q.reg 1 from zl 1, keep 1 (by decide) (by decide) (by decide)]
      change x.reg (ctl J 9) = _; rw [xh 9 (by decide)]; simp [reg]
    · rw [th _ (by decide), show z.reg (ctl J 11) = q.reg 3 from zl 3, keep 3 (by decide) (by decide) (by decide)]
      change x.reg (ctl J 11) = _; rw [xh 11 (by decide)]; simp [reg]
    · exact (th 12 (by decide)).trans z12
    · exact (th 13 (by decide)).trans ((zl 5).trans count)
    · rw [show t.reg (ctl J 22) = v.reg (ctl J 22) from top 6 (by decide)]; simp [reg]
    · rw [show t.reg (ctl J 23) = v.reg (ctl J 23) from top 7 (by decide)]; simp [reg]
    · rw [show t.reg (joint J 6) = v.reg (joint J 6) from congrFun low (rankSide J 6)]
      simp [v, y, a, Store.put]
    · intro i; rw [show t.reg (edit J i) = v.reg (edit J i) from congrFun low (rankBank J i)]
      simp [v, y, a, Store.put]


/-- A suffix search touches consecutive headers through the first
surviving slot or the last bucket. -/
inductive Suffix (m : Rows 12) (last : ℕ) : ℕ → Word → ℕ → Prop
  | found {i r j} (rd : m.lookup i = some r) (hd : r 0 = .ptr j) : Suffix m last i (.ptr j) 1
  | exhausted {r} (rd : m.lookup last = some r) (hd : r 0 = .nil) : Suffix m last last .nil 1
  | skip {i r k w n} (rd : m.lookup i = some r) (nil : r 0 = .nil)
      (ne : i ≠ last) (next : r 2 = .ptr k) (tail : Suffix m last k w n) : Suffix m last i w (n+1)

theorem Suffix.read {m last i w n} (h : Suffix m last i w n) : ∃ r, m.lookup i = some r := by
  cases h with
  | found rd | exhausted rd | skip rd => exact ⟨_, rd⟩

def suffixLoop : Routine (AddRegs J) 12 :=
  .repeatUntil (.equal (ctl J 15) (ctl J 6)) (ctl J 6) (suffixStep J)

theorem findSuffix12_runs {m last i w n} (h : Suffix m last i w n) (u : AddStore J)
    (eq : u.heap = m) (arg : u.reg (ctl J 8) = .ptr i) (end_ : u.reg (ctl J 3) = .ptr last)
    (zero : u.reg (ctl J 6) = .nil) :
    ∃ t, (findSuffix12 J).Runs u t (8 * n + 6) u.size ∧ t.heap = m ∧ t.reg (ctl J 14) = w ∧
      ∀ r, r ≠ ctl J 14 → r ≠ ctl J 15 → t.reg r = u.reg r := by
  have loop {i w n} (p : Suffix m last i w n) (v : AddStore J) (heap : v.heap = m)
      (ptr : v.reg (ctl J 15) = .ptr i) (stop : v.reg (ctl J 3) = .ptr last)
      (nil : v.reg (ctl J 6) = .nil)
      (first : ∀ r, m.lookup i = some r → v.reg (ctl J 14) = r 0) :
      ∃ t, (suffixLoop J).Runs v t (8*n+1) v.size ∧ t.heap = m ∧ t.reg (ctl J 14) = w ∧
        ∀ r, r ≠ ctl J 14 → r ≠ ctl J 15 → t.reg r = v.reg r := by
    induction p generalizing v with
    | found rd hd =>
      have go : (Comparison.equal (ctl J 15) (ctl J 6)).target v = some false := by simp [Comparison.target, ptr, nil]
      have hit : (Comparison.equal (ctl J 14) (ctl J 6)).target v = some false := by
        simp [Comparison.target, first _ rd, hd, nil]
      let t := v.put (ctl J 15) .nil
      have ev : (suffixExit J).exec v = some t := rfl
      have step : (suffixStep J).Runs v t 3 v.size :=
        (Routine.branch_runs hit ((suffixExit J).sound (ctl J 6) ev).1).mono le_rfl (max_self _).le
      have done_ : (Comparison.equal (ctl J 15) (ctl J 6)).target t = some true := by
        simp [Comparison.target, t, Store.put, nil]
      have run := Routine.until_step (reg := ctl J 6) go step (Routine.until_done done_)
      exact ⟨t, run.mono (by decide) (by simp [show t.size = v.size from rfl]), heap,
        by simp [t, Store.put, first _ rd, hd], fun _ _ ne => Function.update_of_ne ne ..⟩
    | exhausted rd hd =>
      have go : (Comparison.equal (ctl J 15) (ctl J 6)).target v = some false := by simp [Comparison.target, ptr, nil]
      have miss : (Comparison.equal (ctl J 14) (ctl J 6)).target v = some true := by
        simp [Comparison.target, first _ rd, hd, nil]
      have same : (Comparison.equal (ctl J 15) (ctl J 3)).target v = some true := by simp [Comparison.target, ptr, stop]
      let t := v.put (ctl J 15) .nil
      have ev : (suffixExit J).exec v = some t := rfl
      have step : (suffixStep J).Runs v t 4 v.size := by
        unfold suffixStep
        exact (Routine.branch_runs miss (Routine.branch_runs same ((suffixExit J).sound (ctl J 6) ev).1)).mono
          le_rfl (by simp)
      have done_ : (Comparison.equal (ctl J 15) (ctl J 6)).target t = some true := by
        simp [Comparison.target, t, Store.put, nil]
      have run := Routine.until_step (reg := ctl J 6) go step (Routine.until_done done_)
      exact ⟨t, run.mono (by decide) (by simp [show t.size = v.size from rfl]), heap,
        by simp [t, Store.put, first _ rd, hd], fun _ _ ne => Function.update_of_ne ne ..⟩
    | @skip i r k w n rd empty ne next tail ih =>
      have go : (Comparison.equal (ctl J 15) (ctl J 6)).target v = some false := by simp [Comparison.target, ptr, nil]
      have miss : (Comparison.equal (ctl J 14) (ctl J 6)).target v = some true := by
        simp [Comparison.target, first _ rd, empty, nil]
      have more : (Comparison.equal (ctl J 15) (ctl J 3)).target v = some false := by
        simp [Comparison.target, ptr, stop, ne]
      obtain ⟨row, read⟩ := tail.read
      let x := (v.put (ctl J 15) (.ptr k)).put (ctl J 14) (row 0)
      have ev : (suffixNext J).exec v = some x := by
        simp [suffixNext, ops, Script.exec, Atom.exec, Store.put, ptr, heap, rd, next, read, x]
      have step : (suffixStep J).Runs v x 6 v.size := by
        unfold suffixStep
        exact (Routine.branch_runs miss (Routine.branch_runs more ((suffixNext J).sound (ctl J 6) ev).1)).mono
          le_rfl (by simp)
      obtain ⟨t, run, out, ans, keep⟩ := ih x heap (by simp [x, Store.put]) (by simp [x, Store.put, stop])
        (by simp [x, Store.put, nil]) (fun r' e => by rw [← Option.some.inj (read.symm.trans e)]; simp [x, Store.put])
      refine ⟨t, (Routine.until_step go step run).mono (by omega) (by simp [show x.size = v.size from rfl]),
        out, ans, ?_⟩
      intro l n14 n15; rw [keep l n14 n15]; simp [x, Store.put, n14, n15]
  obtain ⟨r, rd⟩ := h.read
  let v := (u.put (ctl J 15) (.ptr i)).put (ctl J 14) (r 0)
  have ev : (suffixStart J).exec u = some v := by
    simp [suffixStart, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, arg, eq, rd, v]
  obtain ⟨t, run, out, ans, keep⟩ := loop h v eq (by simp [v, Store.put]) (by simp [v, Store.put, end_])
    (by simp [v, Store.put, zero]) (fun r' e => by rw [← Option.some.inj (rd.symm.trans e)]; simp [v, Store.put])
  refine ⟨t, (Routine.seq_runs (ctl J 6) ((suffixStart J).sound (ctl J 6) ev).1 run).mono ?_
    (max_self _).le, out, ans, ?_⟩
  · simp only [suffixStart, ops, Script.cost]; omega
  · intro l n14 n15; rw [keep l n14 n15]; simp [v, Store.put, n14, n15]


def slotImage (root rb next first last weight rank active peer : Word) : Fin 12 → Word :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (fun _ => .nil)
      0 root) 1 rb) 2 next) 3 first) 4 last) 5 weight) 6 rank) 7 active) 8 peer) 11 peer

def slotHeap (m : Rows 12) (header i last dest : ℕ) (slot : Fin 12 → Word) (count : Word) :=
  putField (putField (putField (putField (m.insert dest slot) i 0 (.ptr dest)) i 1 count)
    header 3 (.ptr dest)) last 2 (.ptr dest)

structure Target (m : Rows 12) (header i last dest : ℕ) (w : Word) (n : ℕ) where
  hdr : Fin 12 → Word
  bucket : Fin 12 → Word
  head : m.lookup header = some hdr
  found : m.lookup i = some bucket
  endMem : last ∈ m
  vacant : m.lookup dest = some (fun _ => .nil)
  hi : header ≠ i
  hd : header ≠ dest
  id : i ≠ dest
  path : Suffix m last i w n

private theorem slotHeapFrame {m f : Rows 12} {header i last dest : ℕ} {w n}
    (x : Target m header i last dest w n) (dis : m.Disjoint f) (slot : Fin 12 → Word) (count : Word) :
    slotHeap (m ∪ f) header i last dest slot count =
      slotHeap m header i last dest slot count ∪ f ∧
    (slotHeap m header i last dest slot count).Disjoint f ∧
    (slotHeap m header i last dest slot count).keys = m.keys := by
  have d := Finmap.mem_of_lookup_eq_some x.vacant
  have h := Finmap.mem_of_lookup_eq_some x.head
  have k := Finmap.mem_of_lookup_eq_some x.found
  have update {a : Rows 12} (sep : a.Disjoint f) {j} (mem : j ∈ a) (field : Fin 12) (v : Word) :
      putField (a ∪ f) j field v = putField a j field v ∪ f ∧ (putField a j field v).Disjoint f := by
    exact ⟨by rw [putField, Finmap.lookup_union_left mem, rows_insert_union (sep _ mem)]; rfl,
      rows_disjoint_insert_left sep (sep _ mem)⟩
  let a := m.insert dest slot
  have dk : a.keys = m.keys := by
    ext j; simp only [a, Finmap.mem_keys, Finmap.mem_insert]
    exact or_iff_right_of_imp (fun e => e.symm ▸ d)
  have mk : i ∈ a := Finmap.mem_insert.mpr (.inr k)
  have mh : header ∈ a := Finmap.mem_insert.mpr (.inr h)
  have ml : last ∈ a := Finmap.mem_insert.mpr (.inr x.endMem)
  obtain ⟨e1, d1⟩ := update (rows_disjoint_insert_left dis (dis _ d)) mk 0 (.ptr dest)
  obtain ⟨e2, d2⟩ := update d1 (putField_mem mk) 1 count
  obtain ⟨e3, d3⟩ := update d2 (putField_mem (putField_mem mh)) 3 (.ptr dest)
  obtain ⟨e4, d4⟩ := update d3 (putField_mem (putField_mem (putField_mem ml))) 2 (.ptr dest)
  unfold slotHeap
  rw [rows_insert_union (dis _ d), e1, e2, e3, e4]
  exact ⟨rfl, d4, (putField_keys (putField_mem (putField_mem (putField_mem ml))) _ _).trans
    ((putField_keys (putField_mem (putField_mem mh)) _ _).trans ((putField_keys (putField_mem mk) _ _).trans
      ((putField_keys mk _ _).trans dk)))⟩

def imageAt (u : AddStore J) (next active peer : Word) :=
  slotImage (u.reg (joint J 6)) (u.reg (edit J 0)) next (u.reg (edit J 1)) (u.reg (edit J 2))
    (u.reg (ctl J 22)) (u.reg (ctl J 12)) active peer

set_option maxHeartbeats 650000 in
private theorem linkSlot_runs (u : AddStore J) {m f : Rows 12} {header i last dest : ℕ} {w n}
    (x : Target m header i last dest w n) (dis : m.Disjoint f) (eq : u.heap = m ∪ f)
    (hd : u.reg (ctl J 0) = .ptr header) (bk : u.reg (ctl J 8) = .ptr i)
    (end_ : u.reg (ctl J 3) = .ptr last) (slot : u.reg (ctl J 7) = .ptr dest) :
    let s := imageAt J u (u.reg (ctl J 15)) (u.reg (ctl J 14)) (x.bucket 0)
    let a := slotHeap m header i last dest s (u.reg (ctl J 13))
    ((linkSlot J).code (ctl J 6)).Runs u ⟨Function.update u.reg (ctl J 5) (x.bucket 0), a ∪ f⟩ 30 u.size ∧
      a.Disjoint f ∧ a.keys = m.keys := by
  intro s a
  obtain ⟨out, sep, keys⟩ := slotHeapFrame x dis s (u.reg (ctl J 13))
  have sub (j r) (rd : m.lookup j = some r) : u.heap.lookup j = some r := by
    rw [eq, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  have ri := sub _ _ x.found
  have rh := sub _ _ x.head
  have rd := sub _ _ x.vacant
  let v := Function.update (Function.update x.bucket 0 (.ptr dest)) 1 (u.reg (ctl J 13))
  let b := ((u.heap.insert dest s).insert i v).insert header (Function.update x.hdr 3 (.ptr dest))
  have live : last ∈ b := Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr
    (Finmap.mem_insert.mpr (.inr (by rw [eq]; exact Finmap.mem_union.mpr (.inl x.endMem)))))))
  obtain ⟨r, read⟩ := Finmap.mem_iff.mp live
  have simpler : slotHeap u.heap header i last dest s (u.reg (ctl J 13)) =
      b.insert last (Function.update r 2 (.ptr dest)) := by
    have tail : putField b last 2 (.ptr dest) = b.insert last (Function.update r 2 (.ptr dest)) := by
      simp [putField, read]
    rw [← tail]
    unfold slotHeap
    congr 1
    simp [putField, b, v, Finmap.lookup_insert_of_ne _ x.id, Finmap.lookup_insert_of_ne _ x.hi,
      Finmap.lookup_insert_of_ne _ x.hd, ri, rh, Finmap.insert_insert]
  rw [← eq, simpler] at out
  refine ⟨((linkSlot J).sound (ctl J 6) ?_).1, sep, keys⟩
  unfold a
  rw [← out]
  simp [linkSlot, ops, Script.exec, Atom.exec, Store.put, hd, bk, end_, slot, ri, rh, rd,
    Finmap.lookup_insert_of_ne _ x.id, Finmap.lookup_insert_of_ne _ x.hi,
    Finmap.lookup_insert_of_ne _ x.hd, Finmap.insert_insert]
  have lookup := read
  unfold b s imageAt slotImage v at lookup
  rw [lookup]; rfl


theorem Suffix.frame {m last i w n} (p : Suffix m last i w n) (f : Rows 12) :
    Suffix (m ∪ f) last i w n := by
  have lift {k r} (h : m.lookup k = some r) : (m ∪ f).lookup k = some r := by
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some h), h]
  induction p with
  | found rd hd => exact .found (lift rd) hd
  | exhausted rd hd => exact .exhausted (lift rd) hd
  | skip rd nil ne next _ ih => exact .skip (lift rd) nil ne next ih

def installed {m header i last dest w n} (x : Target m header i last dest w n) (u : AddStore J) :=
  slotHeap m header i last dest (imageAt J u (if w = .nil then x.hdr 1 else w) w (x.bucket 0))
    (u.reg (ctl J 13))

theorem installSlot12_runs (u : AddStore J) {m f : Rows 12} {header i last dest : ℕ} {w n}
    (x : Target m header i last dest w n) (dis : m.Disjoint f) (eq : u.heap = m ∪ f)
    (hd : u.reg (ctl J 0) = .ptr header) (bk : u.reg (ctl J 8) = .ptr i)
    (end_ : u.reg (ctl J 3) = .ptr last) (slot : u.reg (ctl J 7) = .ptr dest)
    (zero : u.reg (ctl J 6) = .nil) :
    ∃ t, (installSlot12 J).Runs u t (8*n+43) u.size ∧
      t.heap = installed J x u ∪ f ∧ (installed J x u).Disjoint f ∧
      (installed J x u).keys = m.keys ∧ t.reg (ctl J 2) = (if w = .nil then .ptr dest else u.reg (ctl J 2)) ∧
      ∀ k, t.reg (edit J k) = u.reg (edit J k) := by
  obtain ⟨v, run, heap, found, keep⟩ := findSuffix12_runs J (x.path.frame f) u eq bk end_ zero
  have size : v.size = u.size := by simp [PointerMachine.Store.size, heap, eq]
  let branch := Routine.branch (.equal (ctl J 14) (ctl J 6)) ((anchorLast J).code (ctl J 6))
    ((anchorMore J).code (ctl J 6))
  have anchor : ∃ y, branch.Runs v y 5 v.size ∧ y.heap = m ∪ f ∧
      y.reg (ctl J 15) = (if w = .nil then x.hdr 1 else w) ∧
      y.reg (ctl J 2) = (if w = .nil then .ptr dest else u.reg (ctl J 2)) ∧
      ∀ k, k ≠ ctl J 2 → k ≠ ctl J 15 → y.reg k = v.reg k := by
    by_cases h : w = .nil
    · have yes : (Comparison.equal (ctl J 14) (ctl J 6)).target v = some true := by
        simp [Comparison.target, found, h, keep (ctl J 6) (by simp) (by simp), zero]
      let y := (v.put (ctl J 15) (x.hdr 1)).put (ctl J 2) (.ptr dest)
      have ev : (anchorLast J).exec v = some y := by
        simp [anchorLast, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, y,
          keep (ctl J 0) (by simp) (by simp), keep (ctl J 7) (by simp) (by simp), hd, slot, heap,
          Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some x.head), x.head]
      exact ⟨y, (Routine.branch_runs yes ((anchorLast J).sound (ctl J 6) ev).1).mono le_rfl (max_self _).le,
        heap, by simp [h, y, Store.put], by simp [h, y, Store.put], fun k a b => by simp [y, Store.put, a, b]⟩
    · have no : (Comparison.equal (ctl J 14) (ctl J 6)).target v = some false := by
        simp [Comparison.target, found, h, keep (ctl J 6) (by simp) (by simp), zero]
      let y := v.put (ctl J 15) w
      have ev : (anchorMore J).exec v = some y := by
        simp [anchorMore, ops, Script.exec, Atom.exec, Assignment.eval, found, y]
      exact ⟨y, (Routine.branch_runs no ((anchorMore J).sound (ctl J 6) ev).1).mono (by change 3 ≤ 5; decide) (max_self _).le,
        heap, by simp [h, y, Store.put], by simp [h, y, Store.put, keep (ctl J 2) (by simp) (by simp)],
        fun k _ b => by simp [y, Store.put, b]⟩
  obtain ⟨y, br, out, nxt, tail, same⟩ := anchor
  have ctlSame (k) (a : k ≠ 2 := by decide) (b : k ≠ 14 := by decide) (c : k ≠ 15 := by decide) :
      y.reg (ctl J k) = u.reg (ctl J k) :=
    (same _ (by simp [a]) (by simp [c])).trans (keep _ (by simp [b]) (by simp [c]))
  have editSame (k) : y.reg (edit J k) = u.reg (edit J k) :=
    (same _ (by simp) (by simp)).trans (keep _ (by simp) (by simp))
  have root : y.reg (joint J 6) = u.reg (joint J 6) :=
    (same _ (by simp) (by simp)).trans (keep _ (by simp) (by simp))
  obtain ⟨link, sep, keys⟩ := linkSlot_runs J y x dis out ((ctlSame 0).trans hd)
    ((ctlSame 8).trans bk) ((ctlSame 3).trans end_) ((ctlSame 7).trans slot)
  have active := (same (ctl J 14) (by simp) (by simp)).trans found
  have im : imageAt J y (y.reg (ctl J 15)) (y.reg (ctl J 14)) (x.bucket 0) =
      imageAt J u (if w = .nil then x.hdr 1 else w) w (x.bucket 0) := by
    simp only [imageAt, root, editSame, nxt, active, ctlSame 22, ctlSame 12]
  rw [im, ctlSame 13] at link sep keys
  have sy : y.size = v.size := by simp [PointerMachine.Store.size, out, heap]
  exact ⟨_, (Routine.seq_runs (ctl J 6) run (Routine.seq_runs (ctl J 6) br link)).mono
    (by omega) (by simp [sy, size]), rfl, sep, keys, by simp [tail], fun k => by simp [editSame]⟩


/-- Only the register fields used by the journal are observable by its representation. -/
theorem Calls12.regs {c u cs} (h : Calls12 tk b tickets c u cs) {v : EditStore}
    (a : v.reg 5 = u.reg 5) (x : v.reg 45 = u.reg 45) (y : v.reg 46 = u.reg 46) :
    Calls12 tk b tickets c v cs := by
  exact ⟨by rw [a]; exact h.pool, by rw [x, y]; exact h.chain⟩

abbrev ledger (u : AddStore J) := journalOf J (u.base (K := 24))

structure Controls where
  header : ℕ
  anchor : ℕ
  last : ℕ
  dest : ℕ
  stop : ℕ
  rank : ℕ
  count : ℕ

structure Payload (j : ℕ) where
  cursor : ℕ
  rest : Rows 12
  live : Finset Point
  handles : Finset ℕ
  binding : Point → Option ℕ
  chunks : List (List Point)
  weight : ℕ

/-- The reserved slot is blank until the carry stops. During the carry
the incoming block and tree are rooted in registers. -/
structure Holding (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12) (d : Controls) (x : Payload j)
    (u : AddStore J) (z : Operand) (o c : Rows 12) (cs : List RecordKeys.Call) : Prop where
  heap : u.heap = c ∪ (o ∪ (ts ∪ (z.rows ∪ x.rest)))
  sep : c.Disjoint (o ∪ (ts ∪ (z.rows ∪ x.rest)))
  trees : o.Disjoint (ts ∪ (z.rows ∪ x.rest))
  blocks : z.rows.Disjoint (ts ∪ x.rest)
  tickets : ts.Disjoint x.rest
  block : z.stored J (ticketDir b tk)
  dom : ∀ p ∈ z.hist, p ∈ b.domain
  live : z.live = x.live
  handles : z.live.image z.handle = x.handles
  binding : queueHandleAt [z] = x.binding
  weight : z.weight = x.weight
  root : u.reg (joint J 6) = .ptr z.root
  tree : EditTree tk b ts o (ledger J u) x.chunks
  calls : Calls12 tk b ts c (ledger J u) cs
  width : u.reg (edit J 3) = .scalar (rankBudget j)
  nil : u.reg (edit J 4) = .nil
  header : u.reg (ctl J 0) = .ptr d.header
  anchor : u.reg (ctl J 2) = .ptr d.anchor
  last : u.reg (ctl J 3) = .ptr d.last
  empty : u.reg (ctl J 6) = .nil
  dest : u.reg (ctl J 7) = .ptr d.dest
  stop : u.reg (ctl J 8) = .ptr d.stop
  deg : u.reg (ctl J 9) = .scalar (degree j)
  cursor : u.reg (ctl J 11) = .ptr x.cursor
  rank : u.reg (ctl J 12) = .scalar d.rank
  count : u.reg (ctl J 13) = .scalar d.count
  mass : u.reg (ctl J 22) = .scalar x.weight
  zero : u.reg (ctl J 23) = .scalar 0

structure Tier (j : ℕ) where
  peers : List (Slot j)
  route : Tournament.Route (epochHeight j)
  next : ℕ
  rest : Rows 12
  base : ℕ
  event : Promotion

def Tier.after (l : Tier j) (x : Payload j) : Payload j :=
  ⟨l.next, l.rest, x.live ∪ queueLive (l.peers.map Slot.operand),
    x.handles ∪ queueHandles (l.peers.map Slot.operand),
    fun p => if p ∈ x.live then x.binding p else queueHandleAt (l.peers.map Slot.operand) p,
    content l.event.issued.tree,
    x.weight + scanMass l.peers⟩

def Tier.call (b : TicketBook) (l : Tier j) :=
  birthCall b (Maintenance.retiredHandles b.tag l.event) l.event.issued

def batch (x : Payload j) (l : Tier j) (u : AddStore J) (z : Operand) (o : Rows 12) : List (Slot j) :=
  ⟨scratchAddr J u, l.route, z.root, z.handle, z.hist, z.live, x.weight, z.phi,
    u.reg (edit J 0), u.reg (edit J 1), u.reg (edit J 2), x.chunks, z.rows, o⟩ :: l.peers

/-- Separation of one full bucket. The temporary descriptor has the
allocator's next address. The stationary heap is split into the reachable
part needed by J and an arbitrary frame. -/
structure RankSlice (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12)
    (x : Payload j) (l : Tier j) (u : AddStore J) (z : Operand) (o c : Rows 12) where
  row : Fin 12 → Word
  read : u.heap.lookup x.cursor = some row
  next : row 2 = .ptr l.next
  U : Finset Point
  a : Rows 12
  other : Rows 12
  frame : Rows 12
  cells : Rows 12
  old : Rows 12
  residual : other ∪ frame = l.rest
  queue : Queue12 J (ticketDir b tk) U (ts ∪ other) (cells ∪ frame)
    ((batch J x l u z o).map Slot.operand) a
  retire : RetireQueue J b tk ts.keys (a ∪ ((ts ∪ other) ∪ (cells ∪ frame))) (batch J x l u z o) old
  heap : (u.heap.insert x.cursor (clearBucket row)).insert (scratchAddr J u) (incoming J u (row 0)) =
    c ∪ (old ∪ (a ∪ ((ts ∪ other) ∪ (cells ∪ frame))))
  sep : c.Disjoint (old ∪ (a ∪ ((ts ∪ other) ∪ (cells ∪ frame))))
  trees : old.Disjoint (a ∪ ((ts ∪ other) ∪ (cells ∪ frame)))
  tickets : ts.Disjoint (other ∪ frame)
  descriptors : cells.Disjoint frame
  keys : cells.keys = (queueIds ((batch J x l u z o).map Slot.operand)).toFinset
  domain : ∀ p ∈ U, p ∈ b.domain

structure FullRank (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12) (d : Controls)
    (x : Payload j) (l : Tier j) : Prop where
  more : x.cursor ≠ d.stop
  count : l.peers.length + 1 = degree j
  size : (l.after x).weight = x.weight * degree j
  grows : x.weight ≤ scanMass l.peers
  pos : 0 < x.weight
  cap : (l.after x).weight ≤ 2^(j+1)
  align : x.chunks :: l.peers.map Slot.chunks = l.event.old.map (List.map Piece.points)
  issued : (Outer.Catalog.build l.base (rankBudget j) (UpperChain (l.after x).live)).ret = l.event.issued
  slice : ∀ {u z o c cs}, Holding J b tk ts d x u z o c cs → Nonempty (RankSlice J b tk ts x l u z o c)

structure IssuedRows (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12) : Prop where
  closed : Closed6 ts.keys ts
  points : ∀ q, issuedTag b q ∈ Finset.range b.next →
    PointAt12 ts (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q)

def tierBank (l : Tier j) := queueBank (l.peers.map Slot.operand)

variable {d : Controls} {x : Payload j} {l₁ : Tier j} {u : AddStore J} {z : Operand}
  {o c ts : Rows 12} {cs : List RecordKeys.Call}


def stepSpace (J : PhysJoinDelete M) (n : ℕ) := (2*J.C+12)*n + J.C + 9

set_option maxHeartbeats 600000 in
theorem carryStep12_runs (big : 256 ≤ j) (dir : IssuedRows b tk ts)
    (h : Holding J b tk ts d x u z o c cs) (level : FullRank J b tk ts d x l₁) :
    ∃ t z' o' c' work, (carryStep12 J).Runs u t work (u.size + stepSpace J (l₁.after x).weight) ∧
      work + blockPotential J j z'.phi z'.live ≤ z.phi + tierBank l₁ +
        rankRate J * (degreeLog j+1) * (l₁.after x).weight + 33 ∧
      Holding J b tk ts d (l₁.after x) t z' o' c' (cs ++ [l₁.call b]) := by
  obtain ⟨a⟩ := level.slice h
  obtain ⟨v, enq, hp, nxt, mul, ptr, zero, cur, gh, gt, ek, ck⟩ :=
    enqueue12_runs J u h.cursor a.read h.nil h.zero h.mass h.deg
  let xs := batch J x l₁ u z o
  have mass : scanMass xs = (l₁.after x).weight := by simp [xs, batch, scanMass, Tier.after]
  have live : queueLive (xs.map Slot.operand) = (l₁.after x).live := by
    simp [xs, batch, queueLive, Slot.operand, Tier.after, h.live]
  have handles : queueHandles (xs.map Slot.operand) = (l₁.after x).handles := by
    simp [xs, batch, queueHandles, Slot.operand, Tier.after, h.handles]
  have binding : queueHandleAt (xs.map Slot.operand) = (l₁.after x).binding := by
    funext p
    by_cases hp : p ∈ z.live <;> simp [xs, batch, Tier.after, ← h.binding, ← h.live, queueHandleAt, Slot.operand, hp]
  have align : goneIds b xs = Maintenance.retiredHandles b.tag l₁.event := by
    apply goneIds_eq
    exact level.align
  have journal : Calls12 tk b ts c (ledger J v) cs :=
    h.calls.regs (ek 5 (by decide) (by decide) (by decide)) (ek 45 (by decide) (by decide) (by decide))
      (ek 46 (by decide) (by decide) (by decide))
  have card : xs.length = degree j := by simpa [xs, batch] using level.count
  obtain ⟨y, r, p, q, k, run, price, heap, dis, trees, blocks, stored, subset, eq, wt, addr, binds,
      root, tree, calls, _, width, nil⟩ := promote12_runs J (v.base (K := 24)) xs l₁.base big card
    (mass ▸ level.cap) a.queue a.retire (hp.trans a.heap) a.sep a.trees a.tickets a.descriptors a.keys
    a.domain dir.closed dir.points journal zero ptr ((ek 3 (by decide) (by decide) (by decide)).trans h.width)
    ((ek 4 (by decide) (by decide) (by decide)).trans h.nil) gh gt cur
  rw [mass] at run price wt
  rw [live, level.issued] at tree calls
  rw [align] at calls
  have launch := Routine.bank_runs _ (v.extra (K := 24)) run
  rw [PointerMachine.Store.extend_base] at launch
  let t := y.extend (v.extra (K := 24))
  have back : t.base (K := 24) = y := by simp [t]
  have low (i) : t.reg (edit J i) = y.reg (rankBank J i) := by simp [t, Store.extend, edit]
  have high (i) : t.reg (ctl J i) = v.reg (ctl J i) := by simp [t, Store.extend, Store.extra, ctl]
  have tt : ledger J t = journalOf J y := by unfold ledger; rw [back]
  have tf := a.tickets
  rw [a.residual] at heap dis trees blocks tf
  refine ⟨t, r, p, q, _, (Routine.seq_runs (ctl J 15) enq launch).mono le_rfl ?_, ?_,
    heap, dis, trees, blocks, tf, stored, fun p e => a.domain p (subset e), eq.trans live, addr.trans handles,
    binds.trans binding,
    wt, ?_, tt.symm ▸ tree, tt.symm ▸ calls, (low 3).trans width, (low 4).trans nil, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have sz : v.size ≤ u.size + 1 := enq.output_size
    have base : (v.base (K := 24)).size = v.size := rfl
    unfold stepSpace; omega
  · have budget : queueBank (xs.map Slot.operand) = z.phi + tierBank l₁ := by
      simp [xs, batch, queueBank, tierBank, Slot.operand]
    rw [budget] at price; omega
  · simpa [t, joint, Store.extend] using root
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.header)
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.anchor)
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.last)
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.empty)
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.dest)
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.stop)
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.deg)
  · exact (high _).trans (nxt.trans a.next)
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.rank)
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.count)
  · rw [high, mul, level.size]
  · exact (high _).trans ((ck _ (by decide) (by decide) (by decide)).trans h.zero)


def payloadAfter (x : Payload j) : List (Tier j) → Payload j
  | [] => x
  | l :: ls => payloadAfter (l.after x) ls

def promotedMass (ls : List (Tier j)) := (ls.map (fun l => scanMass l.peers)).sum

def CarryReady (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12) (d : Controls) :
    Payload j → List (Tier j) → Prop
  | x, [] => x.cursor = d.stop
  | x, l :: ls => FullRank J b tk ts d x l ∧ CarryReady b tk ts d (l.after x) ls

theorem payloadAfter_weight (x : Payload j) (ls : List (Tier j)) :
    (payloadAfter x ls).weight = x.weight + promotedMass ls := by
  induction ls generalizing x with
  | nil => simp [payloadAfter, promotedMass]
  | cons l ls ih => rw [payloadAfter, ih]; simp [Tier.after, promotedMass, Nat.add_assoc]

def rankCredit (j depth weight : ℕ) :=
  (rankRate J * (degreeLog j + 1) + 52) * (depth * weight)

/-- Each existing peer contributes its merger potential and its remaining
rank credit. Hidden-vertex credit is discarded when a block is absorbed. -/
def carryCredit : ℕ → List (Tier j) → ℕ
  | _, [] => 0
  | depth, l :: ls => tierBank l + rankCredit J j depth (scanMass l.peers) +
      carryCredit (depth-1) ls

def carrySpace (J : PhysJoinDelete M) (n : ℕ) := (5 * J.C + 33) * n

private theorem stepSpace_le {n m : ℕ} (pos : 0 < n) (le : n ≤ m) :
    stepSpace J (n + m) ≤ carrySpace J m := by
  have a := Nat.mul_le_mul_left (2*J.C+12) le
  have b := Nat.mul_le_mul_left (J.C+9) (show 1 ≤ m by omega)
  unfold stepSpace carrySpace
  rw [Nat.mul_add]
  simp only [Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at a b ⊢
  omega

private theorem spendRank (j depth n m : ℕ) (pos : 0 < n) :
    rankRate J * (degreeLog j+1) * (n+m) + 35 + 16*m + rankCredit J j depth (n+m) ≤
      rankCredit J j (depth+1) n + rankCredit J j (depth+1) m := by
  unfold rankCredit
  rw [← Nat.mul_add, ← Nat.mul_add, Nat.succ_mul depth, Nat.mul_add _ (depth * _), Nat.add_mul _ 52 (n+m)]
  omega

set_option maxHeartbeats 550000 in
theorem carryRanks12_runs (big : 256 ≤ j) (dir : IssuedRows b tk ts) {ls : List (Tier j)} {depth : ℕ}
    (h : Holding J b tk ts d x u z o c cs) (ready : CarryReady J b tk ts d x ls)
    (bound : ls.length ≤ depth) :
    let y := payloadAfter x ls
    ∃ t z' o' c' work, (carryRanks12 J).Runs u t work (u.size + carrySpace J (promotedMass ls)) ∧
      work + 16 * promotedMass ls + blockPotential J j z'.phi z'.live +
        rankCredit J j (depth - ls.length) y.weight ≤
      blockPotential J j z.phi z.live + rankCredit J j depth x.weight + carryCredit J depth ls + 1 ∧
      Holding J b tk ts d y t z' o' c' (cs ++ ls.map (Tier.call b)) := by
  induction ls generalizing x u z o c cs depth with
  | nil =>
    have done_ : (Comparison.equal (ctl J 11) (ctl J 8)).target u = some true := by
      simp [Comparison.target, h.cursor, h.stop, show x.cursor = d.stop from ready]
    exact ⟨u, z, o, c, 1, (Routine.until_done done_).mono le_rfl (Nat.le_add_right ..),
      by simp [promotedMass, payloadAfter, carryCredit]; omega, by simpa [payloadAfter] using h⟩
  | cons l ls ih =>
    obtain ⟨full, tail⟩ := ready
    have go : (Comparison.equal (ctl J 11) (ctl J 8)).target u = some false := by
      simp [Comparison.target, h.cursor, h.stop, full.more]
    obtain ⟨v, r, p, q, k, step, price, next⟩ := carryStep12_runs J big dir h full
    rw [List.length_cons] at bound
    cases depth with
    | zero => omega
    | succ depth =>
      obtain ⟨t, z', o', c', work, loop, pay, out⟩ := ih next tail (Nat.le_of_succ_le_succ bound)
      have mass : promotedMass (l :: ls) = scanMass l.peers + promotedMass ls := by
        simp [promotedMass]
      refine ⟨t, z', o', c', _, (Routine.until_step go step loop).mono le_rfl ?_, ?_, ?_⟩
      · have sz := step.output_size
        have le : stepSpace J (l.after x).weight ≤ carrySpace J (scanMass l.peers) :=
          stepSpace_le J full.pos full.grows
        rw [mass]; unfold carrySpace; rw [Nat.mul_add]
        unfold carrySpace at le
        change v.size ≤ _ at sz
        omega
      · have le := spendRank J j depth _ (scanMass l.peers) full.pos
        have drop : z.phi ≤ blockPotential J j z.phi z.live := Nat.le_add_right ..
        have wt : (l.after x).weight = x.weight + scanMass l.peers := rfl
        rw [wt] at price pay
        simp only [mass, payloadAfter, List.length_cons, Nat.succ_sub_succ_eq_sub,
          carryCredit, Nat.sub_zero, Nat.mul_add 16]
        omega
      · simpa only [payloadAfter, List.map_cons, List.append_assoc, List.singleton_append] using out


theorem seedMap_edit (i : Fin 48) : seedMap J (editBank J i) = edit J i := by
  apply Fin.ext
  simp [seedMap, editBank, edit, rankBank, PairRegs]
  split <;> omega

theorem seedMap_ctl (k i) : seedMap J k ≠ ctl J i := by
  intro h
  have le := k.isLt
  unfold UpdateRegs at le
  have e := congrArg Fin.val h
  simp [seedMap, ctl, RankRegs, PairRegs] at e
  split_ifs at e <;> omega

def singletonPatch (j base : ℕ) (p : Point) :=
  (Outer.Catalog.build base (rankBudget j) [p]).ret

/-- Fresh allocations produced by makeSet and the singleton publication.
The high control registers still belong to the caller. -/
structure Seed (b : TicketBook) (tk : ℕ → ℕ) (j base : ℕ) (p : Point)
    (ts m f : Rows 12) (u : AddStore J) where
  v : AddStore J
  a : Rows 12
  o : Rows 12
  c : Rows 12
  root : ℕ
  handle : ℕ
  phi : ℕ
  heap : v.heap = m ∪ (ts ∪ (c ∪ (o ∪ (a ∪ f))))
  sep : m.Disjoint (ts ∪ (c ∪ (o ∪ (a ∪ f))))
  tickets : ts.Disjoint (c ∪ (o ∪ (a ∪ f)))
  calls : c.Disjoint (o ∪ (a ∪ f))
  trees : o.Disjoint (a ∪ f)
  blocks : a.Disjoint f
  block : Block12 J (ticketDir b tk) root (fun _ => handle) {p} {p} 1 phi a
  rootPtr : v.reg (seedMap J (inputReg J 9)) = .ptr root
  handlePtr : v.reg (seedMap J (inputReg J 8)) = .ptr handle
  tree : EditTree tk b ts o (ledger J v) (content (singletonPatch j base p).tree)
  journal : Calls12 tk b ts c (ledger J v) [birthCall b [] (singletonPatch j base p)]
  width : v.reg (edit J 3) = .scalar (rankBudget j)
  nil : v.reg (edit J 4) = .nil
  saved : ∀ k, v.reg (ctl J k) = u.reg (ctl J k)

variable {p : Point} {base : ℕ} {m f : Rows 12}

abbrev seedView (u : AddStore J) := RegisterMap.gather (seedMap J) u

theorem startAdd12_runs (u : AddStore J) {rt count pow hd state}
    (book : TicketRep12 tickets b rt count pow hd state)
    (big : 256 ≤ j) (known : p ∈ b.domain) (base : ℕ)
    (eq : u.heap = tickets ∪ (m ∪ f)) (tf : tickets.Disjoint (m ∪ f)) (mf : m.Disjoint f)
    (safe : CallSafe12 (R := J.regs) ((seedView J u).base (K := 48)))
    (arg : u.reg (seedMap J (inputReg J 0)) = .ptr (state.tkAddr (b.tag p)))
    (width : u.reg (edit J 3) = .scalar (rankBudget j)) :
    ∃ a : Seed J b state.tkAddr j base p tickets m f u, ∃ work,
      (RegisterMap.program (seedBlock12 J) (seedMap J)).Runs u a.v work (J.C + u.size + 15) ∧
      work + blockPotential J j a.phi {p} ≤ seedRate J * (j+1) := by
  have dir : DirStored10 (ticketDir b state.tkAddr) (Barrier.projectN 2 u.heap) {p} := by
    have sub := book.dirStored10 (S := {p}) (by simpa using known)
    refine ⟨fun q mem => ?_, sub.2⟩
    obtain ⟨r, rd, hx, hy⟩ := sub.1 q mem
    rw [eq, Barrier.projectN_union]
    exact ⟨r, by rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd], hx, hy⟩
  have w : (seedView J u).reg (editBank J 3) = .scalar (rankBudget j) := by
    change u.reg (seedMap J (editBank J 3)) = _
    rw [seedMap_edit, width]
  obtain ⟨y, a, o, c, root, handle, phi, k, run, pay, heap, dc, dt, db, block, rp, hp, tree,
      _, journal, _, wd, nil⟩ :=
    seedBlock12_runs J (seedView J u) p base big known eq tf safe dir book.closed6 (ticketPoints12 book) arg w
  have launch := RegisterMap.runs (seedBlock12 J) (seedMap J) u.reg run
  unfold seedView at launch
  rw [RegisterMap.store_gather] at launch
  let v := RegisterMap.store (seedMap J) u.reg y
  have outside (k) : v.reg (ctl J k) = u.reg (ctl J k) := RegisterMap.outside _ _ _ (fun i => seedMap_ctl J i k)
  have inside (k) : v.reg (seedMap J k) = y.reg k := RegisterMap.inside ..
  have same (k) : v.reg (edit J k) = y.reg (editBank J k) := by rw [← seedMap_edit, inside]
  have desk : ledger J v = deskOf J y := by
    have regs : (ledger J v).reg = (deskOf J y).reg := funext same
    exact congrArg (fun r => PointerMachine.Store.mk r y.heap) regs
  obtain ⟨perm, sep, td, cd, od, ad⟩ := eraseOutput dc dt db tf mf
  exact ⟨⟨v, a, o, c, root, handle, phi, heap.trans perm, sep, td, cd, od, ad, block,
    (inside _).trans rp, (inside _).trans hp, desk.symm ▸ tree, desk.symm ▸ journal,
    (same 3).trans wd, (same 4).trans nil, outside⟩, k, launch, pay⟩


structure AddSite (m ts : Rows 12) (ticket : ℕ) where
  header : ℕ
  anchor : ℕ
  first : ℕ
  last : ℕ
  stop : ℕ
  size : ℕ
  row : Fin 12 → Word
  entry : Fin 12 → Word
  read : m.lookup header = some row
  firstPtr : row 2 = .ptr first
  endMem : anchor ∈ m
  lookup : ts.lookup ticket = some entry
  blank : entry 7 = .nil ∧ entry 8 = .nil ∧ entry 9 = .nil
  next : neighbor m (row 0)
  ids : List ℕ
  moved : List ℕ

variable {ticket : ℕ}

def AddSite.controls (s : AddSite m tickets ticket) (dest : ℕ) : Controls :=
  ⟨s.header, s.anchor, s.last, dest, s.stop, s.ids.length, s.size⟩

def Seed.start (a : Seed J b tk j base p tickets m f u) (site : AddSite m tickets ticket) : Payload j :=
  ⟨site.first, reserved J a.v m site.header site.anchor ticket (site.row 0) ∪ f, {p}, {a.handle},
    fun q => if q = p then some a.handle else none,
    content (singletonPatch j base p).tree, 1⟩

def Seed.blockData (a : Seed J b tk j base p tickets m f u) : Operand :=
  ⟨scratchAddr J a.v, a.root, fun _ => a.handle, {p}, {p}, 1, a.phi, a.a⟩

structure Planned (a : Seed J b tk j base p tickets m f u) (site : AddSite m tickets ticket)
    (ts : Rows 12) : Prop where
  path : RankPrefix (reserved J a.v m site.header site.anchor ticket (site.row 0) ∪
    (marked J a.v tickets ticket site.entry ∪ (a.c ∪ (a.o ∪ (a.a ∪ f)))))
    (degree j) site.first site.ids site.stop site.size
  move : OwnerPrefix (reserved J a.v m site.header site.anchor ticket (site.row 0)) site.ids.length
    (scratchAddr J a.v) (marked J a.v tickets ticket site.entry) (site.row 0) site.moved ts

def MarksAfter (before after : Rows 12) (ticket handle dest cell : ℕ) (moved : List ℕ) :=
  ∀ i r, before.lookup i = some r → after.lookup i = some
    (if i = ticket then markRow r (.ptr handle) (.ptr dest) (.ptr cell)
     else if i ∈ moved then Function.update r 8 (.ptr dest) else r)

theorem Planned.effects {a : Seed J b tk j base p tickets m f u} {site : AddSite m tickets ticket}
    (h : Planned J a site ts) :
    MarksAfter tickets ts ticket a.handle (scratchAddr J a.v) (cellAddr J a.v) site.moved := by
  intro i r rd
  have changed := h.move.effects.2.2
  by_cases e : i = ticket
  · subst i
    have er := Option.some.inj (rd.symm.trans site.lookup)
    subst r
    have rd' : (marked J a.v tickets ticket site.entry).lookup ticket =
        some (markRow site.entry (.ptr a.handle) (.ptr (scratchAddr J a.v)) (.ptr (cellAddr J a.v))) := by
      simp [marked, a.handlePtr]
    rw [changed _ _ rd', ite_eq_left rfl]
    split
    · congr 1
      funext k
      by_cases h : k = 8 <;> simp [markRow, h]
    · rfl
  · rw [changed _ _ (show (marked J a.v tickets ticket site.entry).lookup i = some r by
      rw [marked, Finmap.lookup_insert_of_ne _ e, rd]), ite_eq_right e]

private theorem packSeed {a b c d m f : Rows 12}
    (am : a.Disjoint (m ∪ (b ∪ (c ∪ (d ∪ f))))) (mf : m.Disjoint (b ∪ (c ∪ (d ∪ f))))
    (bc : b.Disjoint (c ∪ (d ∪ f))) (cd : c.Disjoint (d ∪ f)) (df : d.Disjoint f) :
    a ∪ (m ∪ (b ∪ (c ∪ (d ∪ f)))) = b ∪ (c ∪ (a ∪ (d ∪ (m ∪ f)))) ∧
      b.Disjoint (c ∪ (a ∪ (d ∪ (m ∪ f)))) ∧ c.Disjoint (a ∪ (d ∪ (m ∪ f))) ∧
      d.Disjoint (a ∪ (m ∪ f)) ∧ a.Disjoint (m ∪ f) := by
  simp only [rows_disjoint_union_right] at am mf bc cd ⊢
  refine ⟨?_, ⟨bc.1, rows_disjoint_comm am.2.1, bc.2.1, rows_disjoint_comm mf.1, bc.2.2⟩,
    ⟨rows_disjoint_comm am.2.2.1, cd.1, rows_disjoint_comm mf.2.1, cd.2⟩,
    ⟨rows_disjoint_comm am.2.2.2.1, rows_disjoint_comm mf.2.2.1, df⟩, am.1, am.2.2.2.2⟩
  rw [swapRows mf.1, swapRows mf.2.1, swapRows mf.2.2.1, swapRows am.2.1, swapRows am.2.2.1]

structure AddArgs (u : AddStore J) (site : AddSite m tickets ticket) (j : ℕ) : Prop where
  header : u.reg (ctl J 0) = .ptr site.header
  ticketPtr : u.reg (ctl J 1) = .ptr ticket
  anchor : u.reg (ctl J 2) = .ptr site.anchor
  last : u.reg (ctl J 3) = .ptr site.last
  deg : u.reg (ctl J 9) = .scalar (degree j)

theorem prepareAdd12_runs (a : Seed J b tk j base p tickets m f u) {site : AddSite m tickets ticket}
    (known : p ∈ b.domain) (args : AddArgs J u site j) (plan : Planned J a site ts) :
    ∃ t, (planAdd12 J).Runs a.v t (11*site.ids.length + 16*site.moved.length + 80) (a.v.size + 2) ∧
      ts.keys = tickets.keys ∧ Barrier.projectN 6 ts = Barrier.projectN 6 tickets ∧
      Holding J b tk ts (site.controls (scratchAddr J a.v)) (a.start J site) t (a.blockData J) a.o a.c
        [birthCall b [] (singletonPatch j base p)] := by
  obtain ⟨t, run, heap, sep, mf, _, keys, proj, reg⟩ := planAdd12_runs J a.v a.heap a.sep a.tickets
    ((a.saved 0).trans args.header) ((a.saved 1).trans args.ticketPtr) ((a.saved 2).trans args.anchor)
    ((a.saved 9).trans args.deg) site.read site.firstPtr site.endMem site.lookup site.next plan.path plan.move
  obtain ⟨perm, cd, od, ad, td⟩ := packSeed sep mf a.calls a.trees a.blocks
  have tree : EditTree tk b ts a.o (ledger J t) (content (singletonPatch j base p).tree) := by
    change ChunkTreeRep12 _ _ ts.keys (t.reg (edit J 0)) (t.reg (edit J 1)) (t.reg (edit J 2)) _ _
    rw [reg.saved, reg.saved, reg.saved, keys]
    exact a.tree
  have journal := (a.journal.reticket proj).regs (v := ledger J t) (reg.saved 5) (reg.saved 45) (reg.saved 46)
  exact ⟨t, run, keys, proj, heap.trans perm, cd, od, ad, td, a.block,
    by simpa [Seed.blockData] using known, rfl, by simp [Seed.blockData, Seed.start],
    by funext q; simp [Seed.blockData, Seed.start, queueHandleAt], rfl,
    reg.root.trans a.rootPtr, tree, journal, (reg.saved 3).trans a.width, (reg.saved 4).trans a.nil,
    reg.header.trans ((a.saved 0).trans args.header), reg.ancestor.trans ((a.saved 2).trans args.anchor),
    reg.last.trans ((a.saved 3).trans args.last), reg.nil, reg.slot, reg.stopPtr,
    reg.degree.trans ((a.saved 9).trans args.deg), reg.cursor, reg.rank, reg.count, by simpa [Seed.start] using reg.weight, reg.zero⟩


/-- The untouched part of the primary heap, with the target header
exposed for the last four stores. The external frame can include nav rows. -/
structure Destination (s : Catalog.Frame hs A j) (d : Controls) (x : Payload j) (frame : Rows 12) where
  residual : Rows 12
  route : Tournament.Route (epochHeight j)
  active : Word
  distance : ℕ
  target : Target residual d.header d.stop d.last d.dest active distance
  distinct : d.last ≠ d.dest
  rest : x.rest = residual ∪ frame
  sep : residual.Disjoint frame
  short : distance ≤ rankCapacity j
  lines : x.live = (s.epoch.head.blocks.get route).lines
  mass : x.weight = (s.epoch.head.blocks.get route).weight
  chunks : x.chunks = content (s.chunks.get route)

variable {frame : Rows 12}

def Destination.rows (a : Destination s d x frame) (v : Slot j) :=
  slotHeap a.residual d.header d.stop d.last d.dest
    (slotImage (.ptr v.root) v.rb (if a.active = .nil then a.target.hdr 1 else a.active)
      v.first v.last (.scalar v.weight) (.scalar d.rank) a.active (a.target.bucket 0)) (.scalar d.count)

theorem Destination.links (a : Destination s d x frame) (v : Slot j) (addr : v.addr = d.dest) :
    v.Links (a.rows v) a.active := by
  unfold Slot.Links
  rw [addr, Destination.rows, slotHeap, putField_other a.distinct.symm,
    putField_other a.target.hd.symm, putField_other a.target.id.symm, putField_other a.target.id.symm,
    Finmap.lookup_insert]
  exact ⟨_, rfl, by simp [slotImage]⟩

structure Installed (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12)
    (a : Destination s d x frame) (t : AddStore J) (v : Slot j) (c : Rows 12)
    (cs : List RecordKeys.Call) : Prop where
  heap : t.heap = a.rows v ∪ (ts ∪ (c ∪ (v.chunkRows ∪ (v.blockRows ∪ frame))))
  sep : (a.rows v).Disjoint (ts ∪ (c ∪ (v.chunkRows ∪ (v.blockRows ∪ frame))))
  tickets : ts.Disjoint (c ∪ (v.chunkRows ∪ (v.blockRows ∪ frame)))
  journal : c.Disjoint (v.chunkRows ∪ (v.blockRows ∪ frame))
  trees : v.chunkRows.Disjoint (v.blockRows ∪ frame)
  block : v.blockRows.Disjoint frame
  keys : (a.rows v).keys = a.residual.keys
  address : v.addr = d.dest
  route : v.route = a.route
  stored : Slot.Stored J b tk ts.keys v
  aligned : v.Matches s
  links : v.Links (a.rows v) a.active
  handles : v.live.image v.handle = x.handles
  binding : ∀ p ∈ v.live, x.binding p = some (v.handle p)
  anchor : t.reg (ctl J 2) = (if a.active = .nil then .ptr d.dest else .ptr d.anchor)
  calls : Calls12 tk b ts c (ledger J t) cs

theorem finishAdd12_runs (h : Holding J b tk ts d x u z o c cs) (pos : 0 < x.weight)
    (a : Destination s d x frame) {rt count pow hd state}
    (book : TicketRep12 ts b rt count pow hd state) (tkEq : tk = state.tkAddr) :
    ∃ t v, (installSlot12 J).Runs u t (8*rankCapacity j + 43) u.size ∧
      Installed J b tk ts a t v c cs ∧ v.phi = z.phi ∧ v.live = z.live ∧ v.weight = x.weight := by
  have heap := h.heap
  have sep := h.sep
  have trees := h.trees
  have blocks := h.blocks
  have tickets := h.tickets
  rw [a.rest] at heap sep trees blocks tickets
  obtain ⟨perm, mf, tf, cf, ofr, bf⟩ := eraseOutput sep trees blocks tickets a.sep
  obtain ⟨t, run, out, dis, keys, anchor, keep⟩ := installSlot12_runs J u a.target mf
    (heap.trans perm) h.header h.stop h.last h.dest h.empty
  let v : Slot j := ⟨d.dest, a.route, z.root, z.handle, z.hist, z.live, z.weight, z.phi,
    u.reg (edit J 0), u.reg (edit J 1), u.reg (edit J 2), x.chunks, z.rows, o⟩
  have im : installed J a.target u = a.rows v := by
    simp only [installed, imageAt, Destination.rows, v, h.root, h.mass, h.rank, h.count, h.weight]
  rw [im] at out dis keys
  have lines := h.live.trans a.lines
  have stored : Slot.Stored J b tk ts.keys v := by
    refine ⟨h.block, h.tree, ?_, pos.trans_eq h.weight.symm, ?_⟩
    · change x.chunks.flatten = UpperChain z.live
      rw [a.chunks, lines, content, ← List.flatMap_def]
      exact (s.valid a.route).1
    · intro p mem
      have dom := h.dom p mem
      obtain ⟨r, rd, _⟩ := book.pointAt12 dom
      rw [tkEq]
      exact ⟨dom, Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)⟩
  have short := a.short
  rw [h.anchor] at anchor
  exact ⟨t, v, run.mono (by omega) le_rfl,
    ⟨out, dis, tf, cf, ofr, bf, keys, rfl, rfl, stored, ⟨lines, h.weight.trans a.mass, a.chunks⟩,
      a.links v rfl, h.handles, by
        intro p hp
        change p ∈ z.live at hp
        simp [← h.binding, queueHandleAt, hp, v], anchor, h.calls.regs (keep 5) (keep 45) (keep 46)⟩, rfl, rfl, h.weight⟩

theorem Calls12.toList {c u cs} (h : Calls12 tk b tickets c u cs) :
    CallList12 tk (Finset.range b.next) b.tag tickets c (u.reg 45) cs := by
  obtain ⟨_, chain⟩ := h.chain
  exact chain.toList


/-- Potential of the occupied lower ranks, independent of the addresses
chosen by the allocator during a carry. -/
def rankBankBefore : ℕ → List (List (Slot j)) → ℕ
  | _, [] => 0
  | k, vs :: rest => queueBank (vs.map Slot.operand) + rankCredit J j k (scanMass vs) +
      rankBankBefore (k-1) rest

theorem rankBankBefore_eq (ls : List (Tier j)) (k : ℕ) :
    rankBankBefore J k (ls.map Tier.peers) = carryCredit J k ls := by
  induction ls generalizing k with
  | nil => rfl
  | cons l ls ih => simp [rankBankBefore, carryCredit, tierBank, ih]

def addRate (J : PhysJoinDelete M) := seedRate J + 6*rankRate J + 600

def addLimit (J : PhysJoinDelete M) (size count : ℕ) :=
  size + J.C + 17 + carrySpace J count

private theorem addEstimate (big : 256 ≤ j) {n moved mass k₁ k₂ initial final before after : ℕ}
    (depth : n ≤ rankBudget j) (walk : moved ≤ mass)
    (seed : k₁ + initial ≤ seedRate J * (j+1))
    (pay : k₂ + 16*mass + final + after ≤ initial + rankCredit J j (rankBudget j) 1 + before + 1) :
    k₁ + 1 + (11*n + 16*moved + 80 + 1 + (k₂ + 1 + (8*rankCapacity j + 43))) +
      final + after ≤ before + addRate J * (j+1) := by
  have cross := (rank_cross big).2
  have bound := Nat.mul_le_mul_left (rankRate J) cross
  have depth' : rankBudget j ≤ 6*j := by
    have := Nat.mul_le_mul_right (rankBudget j) (Nat.succ_pos (degreeLog j))
    rw [Nat.one_mul] at this; exact this.trans cross
  have sz := rankCapacity_le j big
  rw [rankCredit, Nat.mul_one, Nat.add_mul, Nat.mul_assoc] at pay
  rw [show rankRate J * (6*j) = 6*rankRate J*j by ring] at bound
  rw [addRate, Nat.add_mul, Nat.add_mul, Nat.mul_add (6*rankRate J)]
  omega

/-- The rank decomposition is parametric in new addresses. Only the old
peer groups and abstract promotions are fixed by the caller. -/
structure AddPartition (e : Catalog.Frame.Addition s p) (site : AddSite m tickets (tk (b.tag p)))
    (groups : List (List (Slot j))) (frame : Rows 12)
    (a : Seed J b tk j s.fresh p tickets m f u) where
  markedRows : Rows 12
  levels : List (Tier j)
  plan : Planned J a site markedRows
  peers : levels.map Tier.peers = groups
  events : levels.map Tier.event = e.data.joins
  ready : CarryReady J b tk markedRows (site.controls (scratchAddr J a.v)) (a.start J site) levels
  target : Destination e.after (site.controls (scratchAddr J a.v))
    (payloadAfter (a.start J site) levels) frame

theorem tierCalls {e : Catalog.Frame.Addition s p} {levels : List (Tier j)}
    (events : levels.map Tier.event = e.data.joins) :
    [birthCall b [] (singletonPatch j s.fresh p)] ++ levels.map (Tier.call b) =
      (e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag) := by
  rw [addition_journal_eq, ← events, List.map_map]
  rfl


private theorem skipRows {a b : Rows 12} {i r} (sep : a.Disjoint b) (rd : b.lookup i = some r) :
    (a ∪ b).lookup i = some r := by
  rw [Finmap.lookup_union_right (fun m => sep _ m (Finmap.mem_of_lookup_eq_some rd)), rd]

set_option maxHeartbeats 650000 in
/-- Real insertion from a factored rank layout. The rank partition depends
on the fresh addresses, but the bank charged here depends only on old peers.
The postcondition exposes the exact final heap, the scan and ticket writes
and the named call chain, including every intermediate birth. -/
theorem primaryAdd12_runs (u : AddStore J) {rt count pow hd state} {old frame : Rows 12}
    (e : Catalog.Frame.Addition s p) (book : TicketRep12 tickets b rt count pow hd state)
    (site : AddSite m tickets (state.tkAddr (b.tag p))) (groups : List (List (Slot j)))
    (big : 256 ≤ j) (known : p ∈ b.domain)
    (eq : u.heap = tickets ∪ (m ∪ (old ∪ frame))) (tf : tickets.Disjoint (m ∪ (old ∪ frame)))
    (mf : m.Disjoint (old ∪ frame)) (ofr : old.Disjoint frame)
    (safe : CallSafe12 (R := J.regs) ((seedView J u).base (K := 48)))
    (arg : u.reg (seedMap J (inputReg J 0)) = .ptr (state.tkAddr (b.tag p)))
    (width : u.reg (edit J 3) = .scalar (rankBudget j)) (args : AddArgs J u site j)
    (length : site.ids.length = groups.length) (depth : groups.length ≤ rankBudget j)
    (walk : site.moved.length ≤ (groups.map scanMass).sum)
    (volume : (groups.map scanMass).sum ≤ s.epoch.count)
    (partition : ∀ a : Seed J b state.tkAddr j s.fresh p tickets m (old ∪ frame) u,
      Nonempty (AddPartition J e site groups frame a)) :
    ∃ a : Seed J b state.tkAddr j s.fresh p tickets m (old ∪ frame) u,
    ∃ parts : AddPartition J e site groups frame a, ∃ t v c work,
      (primaryAdd12 J).Runs u t work (addLimit J u.size s.epoch.count) ∧
      work + blockPotential J j v.phi v.live + rankCredit J j (rankBudget j - groups.length) v.weight ≤
        rankBankBefore J (rankBudget j) groups + addRate J * (j+1) ∧
      TicketRep12 parts.markedRows b rt count pow hd state ∧
      MarksAfter tickets parts.markedRows (state.tkAddr (b.tag p)) a.handle
        (scratchAddr J a.v) (cellAddr J a.v) site.moved ∧
      Installed J b state.tkAddr parts.markedRows parts.target t v c
        ((e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) ∧
      CallList12 state.tkAddr (Finset.range b.next) b.tag parts.markedRows c (t.reg (edit J 45))
        ((e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) ∧
      ∀ i ∈ frame, t.heap.lookup i = u.heap.lookup i := by
  obtain ⟨a, k, seed, cost⟩ := startAdd12_runs J u book big known s.fresh eq tf mf safe arg width
  obtain ⟨parts⟩ := partition a
  obtain ⟨w, prepare, keys, proj, held⟩ := prepareAdd12_runs J a known args parts.plan
  have book' := book.updateExtra keys proj
  have dir : IssuedRows b state.tkAddr parts.markedRows := ⟨book'.closed6, ticketPoints12 book'⟩
  have len : parts.levels.length = groups.length := by simpa using congrArg List.length parts.peers
  have mass : promotedMass parts.levels = (groups.map scanMass).sum := by
    simpa [List.map_map, promotedMass, Function.comp_def] using congrArg (fun vs => (vs.map scanMass).sum) parts.peers
  have credit : carryCredit J (rankBudget j) parts.levels = rankBankBefore J (rankBudget j) groups := by
    rw [← rankBankBefore_eq, parts.peers]
  obtain ⟨y, r, o, c, l, carry, pay, held'⟩ :=
    carryRanks12_runs J big dir held parts.ready (len.le.trans depth)
  rw [tierCalls parts.events] at held'
  have pos : 0 < (payloadAfter (a.start J site) parts.levels).weight := by
    rw [payloadAfter_weight]
    exact Nat.add_pos_left (show 0 < 1 by decide) _
  obtain ⟨t, v, install, out, phi, live, wt⟩ := finishAdd12_runs J held' pos parts.target book' rfl
  have run := Routine.seq_runs (ctl J 15) seed (Routine.seq_runs (ctl J 15) prepare
    (Routine.seq_runs (ctl J 15) carry install))
  refine ⟨a, parts, t, v, c, _, run.mono le_rfl ?_, ?_, book', parts.plan.effects J, out,
    out.calls.toList, ?_⟩
  · have sz := seed.output_size
    have ps := prepare.output_size
    have cs := carry.output_size
    have bound : carrySpace J (promotedMass parts.levels) ≤ carrySpace J s.epoch.count :=
      Nat.mul_le_mul_left _ (mass.le.trans volume)
    unfold addLimit; omega
  · rw [phi, live, wt, length]
    rw [mass, len, credit] at pay
    exact addEstimate J big depth walk cost pay
  · intro i mem
    obtain ⟨r, rd⟩ := Finmap.mem_iff.mp mem
    rw [out.heap, eq, skipRows tf (skipRows mf (skipRows ofr rd))]
    exact skipRows out.sep (skipRows out.tickets (skipRows out.journal (skipRows out.trees (skipRows out.block rd))))



variable (J : PhysJoinDelete M)

/-- A single bank for successive insertions and erasures. The factor for a
block depends on its rank, not on the length of the carry being executed. -/
def slotBank (depth : ℕ) (v : Slot j) :=
  blockPotential J j v.phi v.live + rankCredit J j depth v.weight

def tournamentBank : ℕ → List (List (Slot j)) → ℕ
  | _, [] => 0
  | k, vs :: rest => (vs.map (slotBank J k)).sum + tournamentBank (k-1) rest

def Layout.bank (l : Layout j) := tournamentBank J (rankBudget j) l.ranks

theorem tournamentBank_append (k : ℕ) (xs ys : List (List (Slot j))) :
    tournamentBank J k (xs ++ ys) =
      tournamentBank J k xs + tournamentBank J (k - xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [tournamentBank]
  | cons l ls ih =>
    simp only [List.cons_append, tournamentBank, ih, List.length_cons, Nat.add_assoc]
    rw [Nat.sub_sub, Nat.add_comm 1]

theorem rankBankBefore_le (k : ℕ) (xs : List (List (Slot j))) :
    rankBankBefore J k xs ≤ tournamentBank J k xs := by
  induction xs generalizing k with
  | nil => exact le_rfl
  | cons vs xs ih =>
    rw [rankBankBefore, tournamentBank]
    apply Nat.add_le_add _ (ih _)
    induction vs with
    | nil => simp [scanMass, queueBank, rankCredit]
    | cons v vs sub =>
      have drop : v.phi ≤ blockPotential J j v.phi v.live := Nat.le_add_right ..
      have split : rankCredit J j k (v.weight + scanMass vs) =
          rankCredit J j k v.weight + rankCredit J j k (scanMass vs) := by
        unfold rankCredit; simp only [Nat.mul_add]
      change v.phi + queueBank (vs.map Slot.operand) + rankCredit J j k (v.weight + scanMass vs) ≤
        (blockPotential J j v.phi v.live + rankCredit J j k v.weight) + (vs.map (slotBank J k)).sum
      rw [split]; omega

theorem tournamentBank_empty (k n : ℕ) :
    tournamentBank J (j := j) k (List.replicate n []) = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, tournamentBank, ih]

theorem add_amortized {groups : List (List (Slot j))} {v : Slot j}
    (first : List (Slot j)) (tail : List (List (Slot j))) {work : ℕ}
    (pay : work + blockPotential J j v.phi v.live +
        rankCredit J j (rankBudget j - groups.length) v.weight ≤
      rankBankBefore J (rankBudget j) groups + addRate J * (j+1)) :
    work + tournamentBank J (rankBudget j)
      (List.replicate groups.length [] ++ (v :: first) :: tail) ≤
      tournamentBank J (rankBudget j) (groups ++ first :: tail) + addRate J * (j+1) := by
  have le := rankBankBefore_le J (rankBudget j) groups
  rw [tournamentBank_append, tournamentBank_append, tournamentBank_empty, List.length_replicate]
  simp only [tournamentBank, List.map_cons, List.sum_cons, slotBank]
  omega

theorem erase_amortized {v w : Slot j}
    (pre : List (List (Slot j))) (left right : List (Slot j)) (tail : List (List (Slot j))) {work : ℕ}
    (weight : w.weight = v.weight)
    (pay : work + blockPotential J j w.phi w.live ≤
      blockPotential J j v.phi v.live + (deleteRate + J.C + 90) * (j+1)) :
    work + tournamentBank J (rankBudget j) (pre ++ (left ++ w :: right) :: tail) ≤
      tournamentBank J (rankBudget j) (pre ++ (left ++ v :: right) :: tail) +
      (deleteRate + J.C + 90) * (j+1) := by
  rw [tournamentBank_append, tournamentBank_append]
  simp only [tournamentBank, List.map_append, List.sum_append, List.map_cons, List.sum_cons, slotBank, weight]
  omega

theorem PrimaryRep12.volume (h : PrimaryRep12 J s b tk tickets primRows head l)
    {groups tail : List (List (Slot j))} (ranks : l.ranks = groups ++ tail) :
    (groups.map scanMass).sum ≤ s.epoch.count := by
  rw [← h.weight, ranks, List.flatten_append, List.map_append, List.sum_append]
  have eq : (groups.map scanMass).sum = (groups.flatten.map Slot.weight).sum := by
    clear ranks
    induction groups with
    | nil => rfl
    | cons vs gs ih => rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, List.map_append, List.sum_append]; rfl
  rw [eq]; omega

end Add

theorem LivePath12.first {dir m ts prev first last ps ids clean}
    (h : LivePath12 dir m ts prev first last ps ids clean) : neighbor m first := by
  cases h with
  | nil => exact .inl rfl
  | cons rd => exact .inr ⟨_, Finmap.mem_of_lookup_eq_some rd, rfl⟩

theorem LivePath12.neighbors {dir m ts prev first last ps ids clean p i}
    (h : LivePath12 dir m ts prev first last ps ids clean) (back : neighbor m prev)
    (hit : (p, i) ∈ ps.zip ids) :
    i ∈ ids ∧ ∃ r, m.lookup i = some r ∧ r 0 = .ptr (dir.base p) ∧
      neighbor m (r 2) ∧ neighbor m (r 1) := by
  induction h with
  | nil => simp at hit
  | cons rd ticket prev _ _ _ _ tail ih =>
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩ | hit
    · exact ⟨List.mem_cons_self, _, rd, ticket, prev.symm ▸ back, tail.first⟩
    · obtain ⟨mem, read⟩ := ih (.inr ⟨_, Finmap.mem_of_lookup_eq_some rd, rfl⟩) hit
      exact ⟨List.mem_cons_of_mem _ mem, read⟩

/-- Factoring out a selected slot does not require traversing the other
blocks at run time. -/
theorem Slots12.focus {keys m a} {xs : List (Slot j)} {v : Slot j}
    (h : Slots12 J b tk keys m xs a) (hit : v ∈ xs) :
    Slot.Stored J b tk keys v ∧ (∃ w, v.Links m w) ∧
    ∃ rest, a = v.blockRows ∪ (v.chunkRows ∪ rest) ∧
      v.blockRows.Disjoint (v.chunkRows ∪ rest) ∧ v.chunkRows.Disjoint rest := by
  induction h with
  | nil => simp at hit
  | @cons y ys a stored link dc db _ ih =>
    rcases List.mem_cons.mp hit with rfl | hit
    · obtain ⟨cb, ca⟩ := rows_disjoint_union_right.mp dc
      exact ⟨stored, ⟨_, link⟩, a, swapRows cb a,
        rows_disjoint_union_right.mpr ⟨rows_disjoint_comm cb, db⟩, ca⟩
    obtain ⟨rep, links, rest, rfl, bo, cf⟩ := ih hit
    simp only [rows_disjoint_union_right] at dc db bo
    refine ⟨rep, links, y.chunkRows ∪ (y.blockRows ∪ rest), ?_, ?_, ?_⟩
    · rw [swapRows db.1, swapRows dc.2.1, swapRows db.2.1, swapRows dc.2.2.1]
    · simp only [rows_disjoint_union_right]
      exact ⟨bo.1, rows_disjoint_comm dc.2.1, rows_disjoint_comm db.1, bo.2⟩
    · simp only [rows_disjoint_union_right]
      exact ⟨rows_disjoint_comm dc.2.2.1, rows_disjoint_comm db.2.1, cf⟩

def Layout.beforeScan (l : Layout j) := l.header :: (l.buckets ++ l.ranks.flatten.map Slot.addr ++ l.free)
def Layout.anchor (l : Layout j) := l.beforeScan.getLast (by simp [Layout.beforeScan])

theorem PrimaryRep12.anchor_mem (h : PrimaryRep12 J s b tk tickets primRows head l) :
    l.anchor ∈ l.metadata := by
  apply Finmap.mem_keys.mp
  rw [h.keys, List.mem_toFinset]
  have eq : l.spine = l.beforeScan ++ l.scan.reverse := by simp [Layout.beforeScan, Layout.spine]
  rw [eq]
  exact List.mem_append_left _ (List.getLast_mem _)

/-- The live ticket identifies both the separated merger block and the
two writable scan neighbors. The predecessor of the reverse scan is
derived from the same spine used during teardown. -/
theorem PrimaryRep12.eraseSite (h : PrimaryRep12 J s b tk tickets primRows head l)
    {p : Point} (known : p ∈ b.domain) (live : p ∈ s.epoch.lines) :
    ∃ v ∈ l.ranks.flatten, ∃ x : Site v p (tk (b.tag p)) l.metadata tickets,
      x.header = l.header ∧ x.anchor = l.anchor ∧ x.row 0 = .ptr (tk (b.tag p)) ∧
      p ∈ v.live ∧ Slot.Stored J b tk tickets.keys v ∧ v.Matches s ∧ v.weight ≤ s.epoch.count ∧
      ∃ rest, l.owned = v.blockRows ∪ (v.chunkRows ∪ rest) ∧
        v.blockRows.Disjoint (v.chunkRows ∪ rest) ∧ v.chunkRows.Disjoint rest := by
  obtain ⟨r, rd, info⟩ := h.marks p known
  rw [ite_eq_left live] at info
  obtain ⟨v, mem, valid, handle, owner, cell, hit, mark⟩ := info
  obtain ⟨_, hdr, _, _, path⟩ := h.path
  obtain ⟨scan, row, read, ticket, before, after⟩ := path.neighbors (.inl rfl) hit
  obtain ⟨stored, slot, rest⟩ := h.slots.focus mem
  have apart : v.addr ≠ cell := by
    have nd := (List.nodup_cons.mp h.unique).2
    exact (List.nodup_append.mp nd).2.2 v.addr
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem))) cell
      (List.mem_reverse.mpr scan)
  have wt : v.weight ≤ s.epoch.count := by
    rw [← h.weight]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
  exact ⟨v, mem, ⟨l.header, l.anchor, cell, row, r, Finmap.mem_of_lookup_eq_some hdr, h.anchor_mem,
    rd, handle, owner, mark, read, before, after, apart, slot⟩, rfl, rfl, ticket,
    valid, stored, h.matchesFrame v mem, wt, rest⟩

theorem PrimaryRep12.schedule (h : PrimaryRep12 J s b tk tickets primRows head l) :
    l.ranks.length ≤ rankBudget j ∧ ∀ vs ∈ l.ranks, vs.length < degree j := by
  have g : 2 ≤ degree j := Nat.pow_le_pow_right (by decide : 0 < 2) (epoch_scales h.large).1
  have shape : l.ranks.map List.length = Blocks.schedule (degree j) s.epoch.count := by
    have sh : s.epoch.head.ranks.map List.length = Blocks.schedule (degree j) s.epoch.count :=
      s.epoch.valid.2.1.1
    rw [← h.routes] at sh
    simpa [Function.comp_def] using sh
  have height := (Blocks.rank_bound g s.epoch.count).1
  have lg : Nat.log (degree j) s.epoch.count ≤ (j+1)/degreeLog j := by
    simpa [degree, Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := degree j) s.epoch.capacity
  rw [← shape, List.length_map] at height
  refine ⟨height.trans (Nat.add_le_add_left lg 1), ?_⟩
  intro vs mem
  apply (Blocks.schedule_spec g s.epoch.count).1
  rw [← shape]
  exact List.mem_map_of_mem mem



/-- The bucket counts determine the same carry depth as the functional
tournament plan. A spare bucket handles carry past the old highest rank. -/
private theorem planTable {m : Rows 12} {ranks : List (List (Slot j))} {k i ids more g}
    (rows : BucketTable m ranks k (i :: ids)) (links : Arena.SpineAt 2 m (i :: (ids ++ more)))
    (rs : List (List (Slot j))) (eq : ranks.drop k = rs) (cap : rs.length ≤ ids.length)
    (small : ∀ vs ∈ rs, vs.length < g) (two : 2 ≤ g) :
    ∃ path stop, RankPrefix m g i path stop ((Kinetic.plan g rs).first.length + 1) ∧
      path.length = (Kinetic.plan g rs).levels ∧ path.length ≤ rs.length := by
  induction rs generalizing k i ids with
  | nil =>
    obtain ⟨⟨r, rd, _, count⟩, _⟩ := rows
    have none : ranks[k]? = none := by rw [← List.head?_drop, eq]; rfl
    have cnt : r 1 = .scalar ((0 : ℕ) : ℝ) := by simpa [none] using count
    exact ⟨[], i, .finish rd cnt two, rfl, le_rfl⟩
  | cons v vs ih =>
    obtain ⟨⟨r, rd, _, count⟩, _, rest⟩ := rows
    have hit : ranks[k]? = some v := by rw [← List.head?_drop, eq]; rfl
    have cnt : r 1 = .scalar v.length := by simpa [hit] using count
    simp only [Kinetic.plan]
    split
    · next less => exact ⟨[], i, .finish rd cnt less, rfl, Nat.zero_le _⟩
    · next full =>
      cases ids with
      | nil => simp at cap
      | cons a tail =>
        obtain ⟨⟨r', read, next⟩, spine⟩ := links
        have same := Option.some.inj (rd.symm.trans read)
        subst r'
        have drop : ranks.drop (k+1) = vs := by rw [← List.drop_drop, eq]; rfl
        have bound := small v List.mem_cons_self
        have size : v.length = g-1 := by omega
        rw [size] at cnt
        obtain ⟨ps, stop, path, len, le⟩ := ih rest spine drop (Nat.le_of_succ_le_succ cap)
          (fun w h => small w (List.mem_cons_of_mem _ h))
        exact ⟨i :: ps, stop, .full rd cnt next path, by simp [len], Nat.succ_le_succ le⟩

theorem PrimaryRep12.addSite (h : PrimaryRep12 J s b tk tickets primRows head l)
    {p : Point} (known : p ∈ b.domain) (fresh : p ∉ s.epoch.lines) (moved : List ℕ) :
    ∃ site : AddSite l.metadata tickets (tk (b.tag p)),
      site.header = l.header ∧ site.anchor = l.anchor ∧ site.moved = moved ∧
      Arena.front l.buckets.reverse head = .ptr site.last ∧
      RankPrefix l.metadata (degree j) site.first site.ids site.stop site.size ∧
      site.ids.length = (Kinetic.plan (degree j) l.ranks).levels ∧
      site.ids.length ≤ l.ranks.length ∧ site.ids.length ≤ rankBudget j := by
  obtain ⟨entry, rd, blank⟩ := h.marks p known
  rw [ite_eq_right fresh] at blank
  obtain ⟨row, read, _, _, path⟩ := h.path
  obtain ⟨depth, small⟩ := h.schedule
  have two : 2 ≤ degree j := Nat.pow_le_pow_right (by decide : 0 < 2) (epoch_scales h.large).1
  have count := h.count
  have table := h.table
  have spine := h.spine
  simp only [Layout.spine, List.append_assoc] at spine
  obtain ⟨⟨r, rh, first⟩, links⟩ := spine
  obtain rfl := Option.some.inj (rh.symm.trans read)
  cases buckets : l.buckets with
  | nil => simp [buckets, rankCapacity] at count
  | cons i ids =>
    rw [buckets] at table count first links
    have cap : l.ranks.length ≤ ids.length := by
      unfold rankCapacity at count; simp only [List.length_cons] at count; omega
    obtain ⟨ps, stop, rank, len, le⟩ := planTable table links l.ranks rfl cap small two
    have last : ∃ k, Arena.front (i :: ids).reverse head = .ptr k := by
      rw [List.reverse_cons]
      cases ids.reverse <;> exact ⟨_, rfl⟩
    obtain ⟨last, endPtr⟩ := last
    exact ⟨⟨l.header, l.anchor, i, last, stop, _, r, entry, rh, first, h.anchor_mem, rd, blank,
      path.first, ps, moved⟩, rfl, rfl, rfl, endPtr, rank, len, le, le.trans depth⟩



/-- A point's live address determines its unique tournament route. -/
theorem Slot.Matches.owner {v : Slot j} (h : v.Matches s) {i cell}
    (lookup : s.epoch.head.directory.cells i = some cell) (alive : cell.live = true)
    (live : cell.line ∈ v.live) : v.route = cell.slot := by
  have dir := s.epoch.valid.2.2
  rw [h.1] at live
  obtain ⟨k, c, read, route, valid, eq⟩ := (dir.points v.route cell.line).mp live
  have same := dir.unique k i c cell read lookup valid alive eq
  subst k
  have e := Option.some.inj (read.symm.trans lookup)
  exact route.symm.trans (congrArg _ e)

def SameTicketFields (a b : Rows 12) : Prop :=
  ∀ i r, a.lookup i = some r → ∃ r', b.lookup i = some r' ∧
    ∀ k : Fin 12, k ≠ 7 → k ≠ 8 → k ≠ 9 → r' k = r k

theorem MarksAfter.preserve {a b ticket handle dest cell moved}
    (h : MarksAfter a b ticket handle dest cell moved) : SameTicketFields a b := by
  intro i r read
  refine ⟨_, h i r read, ?_⟩
  intro k a b c
  split
  · exact markRow_other _ _ _ _ _ a b c
  · split <;> simp [b]

theorem Site.preserve {v : Slot j} {p ticket m ts} (x : Site v p ticket m ts) :
    SameTicketFields ts x.cleaned := by
  intro i r rd
  by_cases e : i = ticket
  · subst i
    obtain rfl := Option.some.inj (rd.symm.trans x.ticketRead)
    exact ⟨_, Finmap.lookup_insert _, markRow_other _ _ _ _⟩
  · exact ⟨r, (Finmap.lookup_insert_of_ne _ e).trans rd, fun _ _ _ _ => rfl⟩

/-- The carry preserves each association in the incoming block, including
the newly allocated singleton handle. -/
theorem payloadAfter_binding (x : Payload j) (ls : List (Tier j)) {p : Point} (live : p ∈ x.live) :
    p ∈ (payloadAfter x ls).live ∧ (payloadAfter x ls).binding p = x.binding p := by
  induction ls generalizing x with
  | nil => exact ⟨live, rfl⟩
  | cons l ls ih =>
    obtain ⟨mem, eq⟩ := ih (l.after x) (Finset.mem_union_left _ live)
    exact ⟨mem, eq.trans (ite_eq_left live)⟩

theorem AddPartition.inserted {e : Catalog.Frame.Addition s p} {u : AddStore J} {m f frame groups}
    {site : AddSite m tickets (tk (b.tag p))} {a : Seed J b tk j s.fresh p tickets m f u}
    (part : AddPartition J e site groups frame a) {t v c cs}
    (out : Installed J b tk part.markedRows part.target t v c cs) :
    p ∈ v.live ∧ v.handle p = a.handle ∧
    part.markedRows.lookup (tk (b.tag p)) = some
      (markRow site.entry (.ptr (v.handle p)) (.ptr v.addr) (.ptr (cellAddr J a.v))) := by
  obtain ⟨mem, value⟩ := payloadAfter_binding (a.start J site) part.levels
    (show p ∈ ({p} : Finset Point) from Finset.mem_singleton_self p)
  have bind : (payloadAfter (a.start J site) part.levels).binding p = some a.handle := by
    simpa [Seed.start] using value
  have live : p ∈ v.live := by
    have route : v.route = part.target.route := out.route
    rw [out.aligned.1, route, ← part.target.lines]
    exact mem
  have same := Option.some.inj ((out.binding p live).symm.trans bind)
  refine ⟨live, same, ?_⟩
  rw [same, out.address]
  simpa [AddSite.controls] using part.plan.effects J _ _ site.lookup



/-- Delete directly from a represented catalog. The externally reachable
rows (for example navigation rows) can be put in nav. All remaining frame
rows are arbitrary. -/
theorem PrimaryRep12.erase_runs {rt count pow hd} {state : TicketState}
    (h : PrimaryRep12 J s b state.tkAddr tickets primRows head l)
    (book : TicketRep12 tickets b rt count pow hd state)
    (u : CatalogStore J) {i cell} (e : Catalog.Frame.Erasure s i cell)
    (lookup : s.epoch.head.directory.cells i = some cell) (alive : cell.live = true)
    (known : cell.line ∈ b.domain) (live : cell.line ∈ s.epoch.lines)
    {nav frame : Rows 12}
    (heap : u.heap = l.metadata ∪ (tickets ∪ (l.owned ∪ (nav ∪ frame))))
    (sep : l.metadata.Disjoint (tickets ∪ (l.owned ∪ (nav ∪ frame))))
    (tf : tickets.Disjoint (l.owned ∪ (nav ∪ frame)))
    (ofr : l.owned.Disjoint (nav ∪ frame)) (nf : nav.Disjoint frame)
    (closed : ∀ (v : Slot j) (x : Site v cell.line (state.tkAddr (b.tag cell.line)) l.metadata tickets)
      (rest : Rows 12), v ∈ l.ranks.flatten → x.header = l.header → x.anchor = l.anchor →
      l.owned = v.blockRows ∪ (v.chunkRows ∪ rest) →
      Closed10 (eraseInside x (rest ∪ nav)).keys (eraseInside x (rest ∪ nav)))
    (header : u.reg (frontBank J 0) = head)
    (arg : u.reg (frontBank J 1) = .ptr (state.tkAddr (b.tag cell.line)))
    (anchor : u.reg (frontBank J 2) = .ptr l.anchor)
    (width : u.base.reg (editBank J 3) = .scalar (rankBudget j))
    (nil : ∀ k, u.base.reg (bankReg J k) = .nil) :
    ∃ v ∈ l.ranks.flatten, ∃ x : Site v cell.line (state.tkAddr (b.tag cell.line)) l.metadata tickets,
    ∃ rest t, ∃ w : Slot j, ∃ c work,
      l.owned = v.blockRows ∪ (v.chunkRows ∪ rest) ∧
      (primaryErase12 J).Runs u t work (eraseLimit J u.size v.weight e.data.patch) ∧
      work + blockPotential J j w.phi w.live ≤
        blockPotential J j v.phi v.live + (deleteRate + J.C + 90) * (j+1) ∧
      t.heap = committed x.meta w ∪ (x.cleaned ∪ (c ∪ (w.chunkRows ∪ (w.blockRows ∪ ((rest ∪ nav) ∪ frame))))) ∧
      (committed x.meta w).keys = l.metadata.keys.erase x.cell ∧
      TicketRep12 x.cleaned b rt count pow hd state ∧ SameTicketFields tickets x.cleaned ∧
      Slot.Stored J b state.tkAddr x.cleaned.keys w ∧
      w.addr = v.addr ∧ w.route = v.route ∧ w.root = v.root ∧ w.handle = v.handle ∧ w.weight = v.weight ∧
      w.live = (e.after.epoch.head.blocks.get cell.slot).lines ∧
      w.chunks = content ((e.data.patch.map Patch.tree).getD (s.chunks.get cell.slot)) ∧
      Calls12 state.tkAddr b x.cleaned c (deskOf J t.base)
        ((e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) ∧
      CallList12 state.tkAddr (Finset.range b.next) b.tag x.cleaned c ((deskOf J t.base).reg 45)
        ((e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) ∧
      ∀ k ∈ frame, t.heap.lookup k = u.heap.lookup k := by
  obtain ⟨v, mem, x, hdr, anc, _, member, stored, aligned, wt, rest, rows, db, dc⟩ :=
    h.eraseSite known live
  have route := aligned.owner lookup alive member
  have end_ := closed v x rest mem hdr anc rows
  rw [rows] at heap sep tf ofr
  obtain ⟨bf, cf, rf⟩ := (show v.blockRows.Disjoint (nav ∪ frame) ∧ v.chunkRows.Disjoint (nav ∪ frame) ∧
      rest.Disjoint (nav ∪ frame) by simpa only [rows_disjoint_union_left] using ofr)
  rw [rows_union_assoc v.blockRows, rows_union_assoc v.chunkRows, ← rows_union_assoc rest] at heap sep tf
  have bdis : v.blockRows.Disjoint (v.chunkRows ∪ (rest ∪ nav ∪ frame)) := by
    rw [rows_union_assoc rest, ← rows_union_assoc v.chunkRows]
    exact rows_disjoint_union_right.mpr ⟨db, bf⟩
  have cdis : v.chunkRows.Disjoint (rest ∪ nav ∪ frame) := by
    rw [rows_union_assoc rest]; exact rows_disjoint_union_right.mpr ⟨dc, cf⟩
  have fdis := rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp rf).2, nf⟩
  obtain ⟨t, w, c, work, run, pay, out, dm, dt, dj, do', db', keys, book', stored', addr, route',
      root, handle, weight, _, lines, chunks, calls, _⟩ :=
    primaryErase12_runs J u e v book x h.large stored aligned route member wt heap sep tf bdis cdis fdis
      end_ (header.trans (h.root.trans (congrArg Word.ptr hdr.symm))) arg
      (anchor.trans (congrArg Word.ptr anc.symm)) width nil
  refine ⟨v, mem, x, rest, t, w, c, work, rows, run, pay, out, keys, book', x.preserve, stored',
    addr, route', root, handle, weight, lines, chunks, calls, calls.toList, ?_⟩
  intro k mk
  obtain ⟨r, rd⟩ := Finmap.mem_iff.mp mk
  have read := skipRows fdis rd
  rw [out, heap, skipRows sep (skipRows tf (skipRows bdis (skipRows cdis read)))]
  exact skipRows dm (skipRows dt (skipRows dj (skipRows do' (skipRows db' read))))



def publishRanks (n : ℕ) (v : Slot j) (rs : List (List (Slot j))) :=
  List.replicate n [] ++ (v :: rs.head?.getD []) :: rs.drop 1

private theorem publishBudget {groups : List (List (Slot j))} (rest : List (List (Slot j)))
    {work : ℕ} {v : Slot j}
    (pay : work + blockPotential J j v.phi v.live + rankCredit J j (rankBudget j - groups.length) v.weight ≤
      rankBankBefore J (rankBudget j) groups + addRate J * (j+1)) :
    work + tournamentBank J (rankBudget j) (publishRanks groups.length v rest) ≤
      tournamentBank J (rankBudget j) (groups ++ rest) + addRate J * (j+1) := by
  cases rest with
  | cons vs tail => exact add_amortized J vs tail pay
  | nil =>
    have eq : tournamentBank J (rankBudget j) (groups ++ [[]]) =
        tournamentBank J (rankBudget j) (groups ++ []) := by
      rw [tournamentBank_append, tournamentBank_append]; simp [tournamentBank]
    have bound := add_amortized J [] [] pay
    rw [eq] at bound
    exact bound

/-- Insertion with a represented initial layout and its full tournament
potential. The input partition provides the physical decomposition of the
full ranks, the owner prefix and the alignment with the abstract births. -/
theorem PrimaryRep12.add_runs {rt count pow hd} {state : TicketState}
    (h : PrimaryRep12 J s b state.tkAddr tickets primRows head l)
    (book : TicketRep12 tickets b rt count pow hd state)
    (u : AddStore J) {p : Point} (e : Catalog.Frame.Addition s p)
    (site : AddSite l.metadata tickets (state.tkAddr (b.tag p)))
    (groups rest : List (List (Slot j))) (ranks : l.ranks = groups ++ rest)
    (known : p ∈ b.domain) {frame : Rows 12}
    (heap : u.heap = tickets ∪ (l.metadata ∪ (l.owned ∪ frame)))
    (tf : tickets.Disjoint (l.metadata ∪ (l.owned ∪ frame)))
    (mf : l.metadata.Disjoint (l.owned ∪ frame)) (ofr : l.owned.Disjoint frame)
    (safe : CallSafe12 (R := J.regs) ((seedView J u).base (K := 48)))
    (arg : u.reg (seedMap J (inputReg J 0)) = .ptr (state.tkAddr (b.tag p)))
    (width : u.reg (edit J 3) = .scalar (rankBudget j)) (args : AddArgs J u site j)
    (length : site.ids.length = groups.length) (walk : site.moved.length ≤ (groups.map scanMass).sum)
    (partition : ∀ a : Seed J b state.tkAddr j s.fresh p tickets l.metadata (l.owned ∪ frame) u,
      Nonempty (AddPartition J e site groups frame a)) :
    ∃ a : Seed J b state.tkAddr j s.fresh p tickets l.metadata (l.owned ∪ frame) u,
    ∃ part : AddPartition J e site groups frame a, ∃ t v c work,
      (primaryAdd12 J).Runs u t work (addLimit J u.size s.epoch.count) ∧
      work + tournamentBank J (rankBudget j) (publishRanks groups.length v rest) ≤
        l.bank J + addRate J * (j+1) ∧
      TicketRep12 part.markedRows b rt count pow hd state ∧ SameTicketFields tickets part.markedRows ∧
      p ∈ v.live ∧ v.handle p = a.handle ∧
      part.markedRows.lookup (state.tkAddr (b.tag p)) = some
        (markRow site.entry (.ptr (v.handle p)) (.ptr v.addr) (.ptr (cellAddr J a.v))) ∧
      (∀ i ∈ site.moved, ∀ row, tickets.lookup i = some row →
        part.markedRows.lookup i = some (if i = state.tkAddr (b.tag p) then
          markRow row (.ptr a.handle) (.ptr v.addr) (.ptr (cellAddr J a.v))
          else Function.update row 8 (.ptr v.addr))) ∧
      Installed J b state.tkAddr part.markedRows part.target t v c
        ((e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) ∧
      CallList12 state.tkAddr (Finset.range b.next) b.tag part.markedRows c (t.reg (edit J 45))
        ((e.data.symbolic b.tag).map (RecordKeys.Call.named b.tag)) ∧
      ∀ k ∈ frame, t.heap.lookup k = u.heap.lookup k := by
  have depth := h.schedule.1
  rw [ranks, List.length_append] at depth
  have volume := h.volume J ranks
  obtain ⟨a, part, t, v, c, work, run, pay, book', marks, out, calls, keep⟩ :=
    primaryAdd12_runs J u e book site groups h.large known heap tf mf ofr safe arg width args length
      (by omega) walk volume partition
  obtain ⟨live, handle, read⟩ := part.inserted out
  refine ⟨a, part, t, v, c, work, run, ?_, book', marks.preserve, live, handle, read, ?_, out, calls, keep⟩
  · rw [Layout.bank, ranks]; exact publishBudget rest pay
  · intro i mem row rd
    rw [out.address]
    simpa [AddSite.controls, mem] using marks i row rd


end Journal
end DCH.Unified.Bootstrap.PrimaryCatalog
