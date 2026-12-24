module

public import DCH.Unified.Bootstrap.PrimarySlots
public import DCH.Machine.Until
import Mathlib.Tactic

/-! Primary header, bucket allocation and live-point enumeration.
The header stores the first and last scan cells in 0 and 1 and the first
bucket in 2. Scan cells contain a ticket, successor and predecessor.
The scanner follows predecessors and prepends coordinate pairs, so the
result is in forward order even though it uses no output tail register. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryCatalog
open PointerMachine HeapFrame PrimaryTicket PrimaryCallList Merger.Physical.BridgeCode
open scoped Classical

abbrev PairWords := Word × Word
def pairRow (v : PairWords) (next : Word) : Fin 12 → Word :=
  Function.update (Function.update (Function.update (fun _ => .nil) 0 v.1) 1 v.2) 2 next

def pairPoint (p : Point) : PairWords := (.scalar p.1, .scalar p.2)

/-- Read-only chain in a possibly larger heap. -/
inductive PairChain (a : Rows 12) : Word → List PairWords → List ℕ → Prop
  | nil : PairChain a .nil [] []
  | cons {i v next vs ids} (read : a.lookup i = some (pairRow v next))
      (tail : PairChain a next vs ids) : PairChain a (.ptr i) (v :: vs) (i :: ids)

theorem PairChain.mono {a b : Rows 12} {w vs ids} (h : PairChain a w vs ids)
    (sub : ∀ i r, a.lookup i = some r → b.lookup i = some r) : PairChain b w vs ids := by
  induction h with
  | nil => exact .nil
  | cons rd _ ih => exact .cons (sub _ _ rd) ih

theorem PairChain.spine {a : Rows 12} {w vs ids} (h : PairChain a w vs ids) :
    w = Arena.front ids .nil ∧ Arena.SpineAt 2 a ids ∧ ids.length = vs.length := by
  induction h with
  | nil => exact ⟨rfl, trivial, rfl⟩
  | cons rd _ ih =>
    exact ⟨rfl, ⟨⟨_, rd, (Function.update_self ..).trans ih.1⟩, ih.2.1⟩, congrArg Nat.succ ih.2.2⟩

structure Pairs12 (a : Rows 12) (w : Word) (vs : List PairWords) : Prop where
  chain : ∃ ids, a.keys = ids.toFinset ∧ ids.Nodup ∧ PairChain a w vs ids

theorem Pairs12.empty : Pairs12 ∅ .nil [] := ⟨[], by simp, by simp, .nil⟩

theorem Pairs12.card {a w vs} (h : Pairs12 a w vs) : a.keys.card = vs.length := by
  obtain ⟨ids, keys, nd, chain⟩ := h.chain
  rw [keys, List.toFinset_card_of_nodup nd, chain.spine.2.2]

theorem Pairs12.push {a w vs} (h : Pairs12 a w vs) {i : ℕ} (fresh : i ∉ a.keys) (v : PairWords) :
    Pairs12 (a.insert i (pairRow v w)) (.ptr i) (v :: vs) := by
  obtain ⟨ids, keys, nd, chain⟩ := h.chain
  refine ⟨i :: ids, ?_, List.nodup_cons.mpr ⟨fun m => fresh (keys.symm ▸ List.mem_toFinset.mpr m), nd⟩,
    .cons (Finmap.lookup_insert _) (chain.mono ?_)⟩
  · rw [List.toFinset_cons, ← keys]; ext; simp [Finmap.mem_keys]
  · intro j r rd
    have ne : j ≠ i := fun e => fresh (e ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
    rw [Finmap.lookup_insert_of_ne _ ne, rd]

abbrev Desk := PointerMachine.Store 8 12

/-- Register 1 is the accumulator, registers 3 and 4 are the payload. -/
def writePair : Script 8 12 :=
  ops [.write 7 0 3, .write 7 1 4, .write 7 2 1, .assignment (.copy 7 1)]

def pushPair12 : Routine 8 12 := .seq 6 (Barrier.allocReg 7) (writePair.code 6)

theorem pushPair12_runs (s : Desk) {a f : Rows 12} {vs}
    (eq : s.heap = a ∪ f) (dis : a.Disjoint f) (h : Pairs12 a (s.reg 1) vs) :
    ∃ t a', pushPair12.Runs s t 10 (s.size + 1) ∧
      t.heap = a' ∪ f ∧ a'.Disjoint f ∧ Pairs12 a' (t.reg 1) ((s.reg 3, s.reg 4) :: vs) ∧
      t.size = s.size + 1 ∧ ∀ i, i ≠ 1 → i ≠ 7 → t.reg i = s.reg i := by
  let i := s.heap.keys.sup Nat.succ
  let r := pairRow (s.reg 3, s.reg 4) (s.reg 1)
  have fresh : i ∉ s.heap.keys := fresh_notMem _
  have fa : i ∉ a.keys := fun m => fresh (by rw [eq, Finmap.keys_union]; exact Finset.mem_union_left _ m)
  have ff : i ∉ f := fun m => fresh (Finmap.mem_keys.mpr (by rw [eq]; exact Finmap.mem_union.mpr (.inr m)))
  let u : Desk := ⟨Function.update s.reg 7 (.ptr i), s.heap.insert i (fun _ => .nil)⟩
  let t : Desk := ⟨Function.update u.reg 1 (.ptr i), s.heap.insert i r⟩
  have ev : writePair.exec u = some t := by
    simp [writePair, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, t, u, r, pairRow,
      Finmap.insert_insert]
  have sz (row : Fin 12 → Word) : (s.heap.insert i row).keys.card = s.size + 1 := by
    have k : (s.heap.insert i row).keys = insert i s.heap.keys := by ext; simp [Finmap.mem_keys]
    rw [k, Finset.card_insert_of_notMem fresh]; rfl
  have run : pushPair12.Runs s t _ _ :=
    Routine.seq_runs 6 (Barrier.allocReg_runs s 7) (writePair.sound 6 ev).1
  refine ⟨t, a.insert i r, run.mono le_rfl ?_, ?_, rows_disjoint_insert_left dis ff, ?_, sz r, ?_⟩
  · exact max_le le_rfl (sz _).le
  · change s.heap.insert i r = _; rw [eq, rows_insert_union ff]
  · change Pairs12 _ (Function.update u.reg 1 (.ptr i) 1) _
    rw [Function.update_self]; exact h.push fa _
  · intro j one seven; simp [t, u, one, seven]

def freePairs12 := sweepChain12 (R := 8) 1 7 2 2

theorem freePairs12_runs (s : Desk) {a f : Rows 12} {vs}
    (eq : s.heap = a ∪ f) (dis : a.Disjoint f) (h : Pairs12 a (s.reg 1) vs)
    (zero : s.reg 2 = .nil) :
    ∃ t, freePairs12.Runs s t (4 * vs.length + 1) s.size ∧ t.heap = f ∧ t.reg 1 = .nil ∧
      ∀ i, i ≠ 1 → i ≠ 7 → t.reg i = s.reg i := by
  obtain ⟨ids, keys, nd, chain⟩ := h.chain
  obtain ⟨head, spine, len⟩ := chain.spine
  obtain ⟨t, step, out, no, _, keep⟩ :=
    sweepChain12_runs (R := 8) (rHead := 1) (rNext := 7) (rNil := 2) (by decide) (by decide)
      (by decide) 2 s ids nd (eq ▸ spineAt_union_left spine) head zero
  rw [len] at step
  rw [eq, clearedRows_union_disjoint dis keys.symm] at out
  exact ⟨t, step, out, no, keep⟩

def ScanList12 (a : Rows 12) (w : Word) (ps : List Point) := Pairs12 a w (ps.map pairPoint)
def freeScanList12 := freePairs12

theorem freeScanList12_runs (s : Desk) {a f : Rows 12} {ps}
    (eq : s.heap = a ∪ f) (dis : a.Disjoint f) (h : ScanList12 a (s.reg 1) ps)
    (zero : s.reg 2 = .nil) :
    ∃ t, freeScanList12.Runs s t (4 * ps.length + 1) s.size ∧ t.heap = f ∧ t.reg 1 = .nil ∧
      ∀ i, i ≠ 1 → i ≠ 7 → t.reg i = s.reg i := by
  simpa only [freeScanList12, List.length_map] using freePairs12_runs s eq dis h zero

/-- Backward traversal reads only the predecessor and the point ticket.
The forward links are validated separately by the catalog invariant. -/
inductive ScanBack12 (f : Rows 12) : Word → List Point → Prop
  | nil : ScanBack12 f .nil []
  | cons {i k cell ticket p ps} (read : f.lookup i = some cell)
      (ptr : cell 0 = .ptr k) (base : f.lookup k = some ticket)
      (x : ticket 0 = .scalar p.1) (y : ticket 1 = .scalar p.2)
      (tail : ScanBack12 f (cell 2) ps) : ScanBack12 f (.ptr i) (p :: ps)

def scanRead : Script 8 12 :=
  ops [.read 0 0 5, .read 5 0 3, .read 5 1 4, .read 0 2 0]

def scanLoop : Routine 8 12 :=
  .repeatUntil (.equal 0 2) 6 (.seq 6 (scanRead.code 6) pushPair12)

private theorem scanLoop_runs {f : Rows 12} {w ps} (src : ScanBack12 f w ps)
    (s : Desk) {a : Rows 12} {acc : List Point} (eq : s.heap = a ∪ f)
    (dis : a.Disjoint f) (out : ScanList12 a (s.reg 1) acc)
    (cur : s.reg 0 = w) (zero : s.reg 2 = .nil) :
    ∃ t b, scanLoop.Runs s t (21 * ps.length + 1) (s.size + ps.length) ∧
      t.heap = b ∪ f ∧ b.Disjoint f ∧ ScanList12 b (t.reg 1) (ps.reverse ++ acc) := by
  induction src generalizing s a acc with
  | nil =>
    have done_ : (Comparison.equal 0 2).target s = some true := by simp [Comparison.target, cur, zero]
    exact ⟨s, a, Routine.until_done done_, eq, dis, out⟩
  | @cons i k cell ticket p ps read ptr base x y _ ih =>
    have go : (Comparison.equal 0 2).target s = some false := by simp [Comparison.target, cur, zero]
    have sub : ∀ j r, f.lookup j = some r → s.heap.lookup j = some r := by
      intro j r rd
      rw [eq, Finmap.lookup_union_right (fun m => dis j m (Finmap.mem_of_lookup_eq_some rd)), rd]
    let u := (((s.put 5 (.ptr k)).put 3 (.scalar p.1)).put 4 (.scalar p.2)).put 0 (cell 2)
    have ev : scanRead.exec s = some u := by
      simp [scanRead, ops, Script.exec, Atom.exec, Store.put, cur, sub _ _ read, ptr, sub _ _ base, x, y, u]
    have keep : u.reg 1 = s.reg 1 := by simp [u, Store.put]
    have hz : u.reg 2 = .nil := by simp [u, Store.put, zero]
    obtain ⟨v, b, push, heap, sep, pairs, size, pres⟩ :=
      pushPair12_runs u (a := a) (f := f) eq dis (keep.symm ▸ (show Pairs12 a (s.reg 1) _ from out))
    have next : v.reg 0 = cell 2 := (pres 0 (by decide) (by decide)).trans (by simp [u, Store.put])
    have acc' : ScanList12 b (v.reg 1) (p :: acc) := by
      simpa [ScanList12, pairPoint, u, Store.put] using pairs
    obtain ⟨t, c, rest, final, apart, list⟩ := ih v heap sep acc' next ((pres 2 (by decide) (by decide)).trans hz)
    have body := Routine.seq_runs 6 (scanRead.sound 6 ev).1 push
    have run := Routine.until_step go body rest
    have same : u.size = s.size := rfl
    refine ⟨t, c, run.mono ?_ ?_, final, apart, ?_⟩
    · simp only [scanRead, ops, Script.cost, List.length_cons]; omega
    · rw [List.length_cons]; omega
    · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using list

def scanStart : Script 8 12 :=
  ops [.read 0 1 0, .assignment (.clear 1), .assignment (.clear 2)]

def primaryScan12 : Routine 8 12 := .seq 6 (scanStart.code 6) scanLoop

theorem primaryScan12_runs (s : Desk) {i row ps} (head : s.reg 0 = .ptr i)
    (read : s.heap.lookup i = some row) (src : ScanBack12 s.heap (row 1) ps.reverse) :
    ∃ t b, primaryScan12.Runs s t (21 * ps.length + 8) (s.size + ps.length) ∧
      t.heap = b ∪ s.heap ∧ b.Disjoint s.heap ∧ b.keys.card = ps.length ∧ ScanList12 b (t.reg 1) ps := by
  let u := ((s.put 0 (row 1)).put 1 .nil).put 2 .nil
  have ev : scanStart.exec s = some u := by
    simp [scanStart, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, u, head, read]
  have start : ScanList12 ∅ (u.reg 1) [] := by
    rw [show u.reg 1 = .nil by simp [u, Store.put]]; exact Pairs12.empty
  obtain ⟨t, b, step, heap, sep, list⟩ :=
    scanLoop_runs src u (by change s.heap = _; simp) (fun _ m => (Finmap.notMem_empty m).elim)
      start (by simp [u, Store.put]) (by simp [u, Store.put])
  rw [List.reverse_reverse, List.append_nil] at list
  rw [List.length_reverse] at step
  have run := Routine.seq_runs 6 (scanStart.sound 6 ev).1 step
  refine ⟨t, b, run.mono ?_ ?_, heap, sep, ?_, list⟩
  · simp only [scanStart, ops, Script.cost]; omega
  · have : u.size = s.size := rfl
    omega
  · simpa using Pairs12.card list


/-- Reserve a fixed chain for the epoch, including every rank through the
degree and enough additional headers for the small-degree epochs. -/
def rankCapacity (j : ℕ) := max (Kinetic.degree j) (Kinetic.rankBudget j) + 1

theorem rankCapacity_le (j : ℕ) (big : 256 ≤ j) : rankCapacity j ≤ j + 3 := by
  have dg := (Kinetic.epoch_scales big).2.2.2.2
  have h := Nat.div_le_self (j+1) (Kinetic.degreeLog j)
  unfold rankCapacity Kinetic.rankBudget
  omega

def emptyBucket : PairWords := (.nil, .scalar 0)

def bucketStart : Script 8 12 :=
  ops [.assignment (.clear 1), .assignment (.clear 3), .assignment (.constant 0 4),
    .assignment (.constant 1 5)]

def bucketDec : Script 8 12 := ops [.assignment (.arithmetic .sub 0 5 0)]

def bucketLoop : Routine 8 12 :=
  .repeatUntil (.equal 0 4) 6 (.seq 6 (bucketDec.code 6) pushPair12)

private theorem bucketLoop_runs (n : ℕ) (s : Desk) {a f : Rows 12} {vs}
    (eq : s.heap = a ∪ f) (dis : a.Disjoint f) (out : Pairs12 a (s.reg 1) vs)
    (count : s.reg 0 = .scalar (n : ℝ)) (nil : s.reg 3 = .nil)
    (zero : s.reg 4 = .scalar 0) (one : s.reg 5 = .scalar 1) :
    ∃ t b, bucketLoop.Runs s t (15 * n + 1) (s.size + n) ∧ t.heap = b ∪ f ∧ b.Disjoint f ∧
      Pairs12 b (t.reg 1) (List.replicate n emptyBucket ++ vs) ∧ t.reg 3 = .nil := by
  induction n generalizing s a vs with
  | zero =>
    have done_ : (Comparison.equal 0 4).target s = some true := by simp [Comparison.target, count, zero]
    exact ⟨s, a, Routine.until_done done_, eq, dis, out, nil⟩
  | succ n ih =>
    have go : (Comparison.equal 0 4).target s = some false := by
      simp only [Comparison.target, count, zero, Word.scalar.injEq, Nat.cast_eq_zero, Nat.succ_ne_zero]
      rfl
    let u := s.put 0 (.scalar (n : ℝ))
    have ev : bucketDec.exec s = some u := by
      simp [bucketDec, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, count, one, u]
    have same : u.reg 1 = s.reg 1 := by simp [u, Store.put]
    have x : u.reg 3 = .nil := by simp [u, Store.put, nil]
    have y : u.reg 4 = .scalar 0 := by simp [u, Store.put, zero]
    obtain ⟨v, b, push, heap, sep, pairs, size, pres⟩ :=
      pushPair12_runs u (a := a) (f := f) eq dis (same.symm ▸ out)
    rw [x, y] at pairs
    obtain ⟨t, c, rest, final, apart, list, nz⟩ :=
      ih v heap sep pairs ((pres 0 (by decide) (by decide)).trans (by simp [u, Store.put]))
        ((pres 3 (by decide) (by decide)).trans x) ((pres 4 (by decide) (by decide)).trans y)
        ((pres 5 (by decide) (by decide)).trans (by simp [u, Store.put, one]))
    have run := Routine.until_step go (Routine.seq_runs 6 (bucketDec.sound 6 ev).1 push) rest
    have sameSize : u.size = s.size := rfl
    refine ⟨t, c, run.mono ?_ ?_, final, apart, ?_, nz⟩
    · simp only [bucketDec, ops, Script.cost]; omega
    · omega
    · rw [show List.replicate (n+1) emptyBucket = List.replicate n emptyBucket ++ [emptyBucket] by
        rw [← List.replicate_one (a := emptyBucket), ← List.replicate_add]]
      rw [List.append_assoc]; exact list

def headerFinish : Script 8 12 := ops [.assignment (.clear 4)]

def initHeaders12 : Routine 8 12 :=
  .seq 6 (bucketStart.code 6) (.seq 6 bucketLoop (.seq 6 (headerFinish.code 6) pushPair12))

theorem initHeaders12_runs (s : Desk) (n : ℕ) (count : s.reg 0 = .scalar (n : ℝ)) :
    ∃ t b, initHeaders12.Runs s t (15 * n + 24) (s.size + n + 1) ∧
      t.heap = b ∪ s.heap ∧ b.Disjoint s.heap ∧
      Pairs12 b (t.reg 1) ((.nil, .nil) :: List.replicate n emptyBucket) := by
  let u := (((s.put 1 .nil).put 3 .nil).put 4 (.scalar 0)).put 5 (.scalar 1)
  have ev : bucketStart.exec s = some u := by
    simp [bucketStart, ops, Script.exec, Atom.exec, Assignment.eval, u]
  have pair : Pairs12 ∅ (u.reg 1) [] := by
    rw [show u.reg 1 = .nil by simp [u, Store.put]]; exact Pairs12.empty
  obtain ⟨v, b, loop, heap, sep, list, nil⟩ :=
    bucketLoop_runs n u (f := s.heap) (by change s.heap = _; simp)
      (fun _ m => (Finmap.notMem_empty m).elim) pair (by simp [u, Store.put, count])
      (by simp [u, Store.put]) (by simp [u, Store.put]) (by simp [u, Store.put])
  rw [List.append_nil] at list
  let v' := v.put 4 .nil
  have ev' : headerFinish.exec v = some v' := rfl
  have prev : v'.reg 1 = v.reg 1 := by simp [v', Store.put]
  obtain ⟨t, c, push, final, apart, done_, _, _⟩ :=
    pushPair12_runs v' (a := b) (f := s.heap) heap sep (prev.symm ▸ list)
  rw [show v'.reg 3 = .nil by simp [v', Store.put, nil], show v'.reg 4 = .nil by simp [v', Store.put]] at done_
  have run := Routine.seq_runs 6 (bucketStart.sound 6 ev).1
    (Routine.seq_runs 6 loop (Routine.seq_runs 6 (headerFinish.sound 6 ev').1 push))
  refine ⟨t, c, run.mono ?_ ?_, final, apart, done_⟩
  · simp only [bucketStart, headerFinish, ops, Script.cost]; omega
  · have size := loop.output_size
    have su : u.size = s.size := rfl
    have sv : v'.size = v.size := rfl
    omega


/-- Replace precisely the three fields owned by the primary. -/
def markRow (r : Fin 12 → Word) (handle slot cell : Word) : Fin 12 → Word :=
  Function.update (Function.update (Function.update r 7 handle) 8 slot) 9 cell

theorem markRow_other (r : Fin 12 → Word) (handle slot cell : Word) (i : Fin 12)
    (n7 : i ≠ 7) (n8 : i ≠ 8) (n9 : i ≠ 9) :
    markRow r handle slot cell i = r i := by simp [markRow, n7, n8, n9]

def writeMarks12 : Script 8 12 := ops [.write 0 7 1, .write 0 8 2, .write 0 9 3]

theorem writeMarks12_runs (s : Desk) {tickets f : Rows 12} {i r}
    (eq : s.heap = tickets ∪ f) (dis : tickets.Disjoint f) (arg : s.reg 0 = .ptr i)
    (rd : tickets.lookup i = some r) :
    let tickets' := tickets.insert i (markRow r (s.reg 1) (s.reg 2) (s.reg 3))
    (writeMarks12.code 6).Runs s ⟨s.reg, tickets' ∪ f⟩ 6 s.size ∧
      tickets'.Disjoint f ∧ tickets'.keys = tickets.keys ∧
      Barrier.projectN 6 tickets' = Barrier.projectN 6 tickets ∧
      ∀ j row, tickets.lookup j = some row → ∃ row', tickets'.lookup j = some row' ∧
        ∀ l : Fin 12, l ≠ 7 → l ≠ 8 → l ≠ 9 → row' l = row l := by
  intro tickets'
  have hi := Finmap.mem_of_lookup_eq_some rd
  have nf : i ∉ f := dis i hi
  have read : s.heap.lookup i = some r := by rw [eq, Finmap.lookup_union_left hi, rd]
  have ev : writeMarks12.exec s = some ⟨s.reg, tickets' ∪ f⟩ := by
    simp [writeMarks12, ops, Script.exec, Atom.exec, arg, read, Finmap.insert_insert, tickets', markRow]
    rw [eq, rows_insert_union nf]
  refine ⟨(writeMarks12.sound 6 ev).1, rows_disjoint_insert_left dis nf, ?_, ?_, ?_⟩
  · ext j; simp only [tickets', Finmap.mem_keys, Finmap.mem_insert]
    exact or_iff_right_of_imp (fun e => e.symm ▸ hi)
  · apply Finmap.ext_lookup; intro j
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    by_cases e : j = i
    · subst j; rw [rd]; simp only [tickets', Finmap.lookup_insert, Option.map_some, Option.some.injEq]
      funext l
      exact markRow_other _ _ _ _ (Fin.castAdd 6 l) (by fin_cases l <;> decide)
        (by fin_cases l <;> decide) (by fin_cases l <;> decide)
    · rw [show tickets'.lookup j = tickets.lookup j from Finmap.lookup_insert_of_ne _ e]
  · intro j row read'
    by_cases e : j = i
    · subst j; obtain rfl := Option.some.inj (read'.symm.trans rd)
      exact ⟨_, Finmap.lookup_insert _, markRow_other _ _ _ _⟩
    · exact ⟨row, (Finmap.lookup_insert_of_ne _ e).trans read', fun _ _ _ _ => rfl⟩

/-- Exact scan path with both links, the ticket back-pointer, and the heap
obtained by removing primary ownership. The recursion follows field 1. -/
inductive LivePath12 (d : JoinDelete.Physical.Directory) (cells : Rows 12) :
    Rows 12 → Word → Word → Word → List Point → List ℕ → Rows 12 → Prop
  | nil {tickets prev} : LivePath12 d cells tickets prev .nil prev [] [] tickets
  | cons {tickets prev i row base p ps ids last clean}
      (read : cells.lookup i = some row) (ticket : row 0 = .ptr (d.base p)) (back : row 2 = prev)
      (rd : tickets.lookup (d.base p) = some base) (x : base 0 = .scalar p.1) (y : base 1 = .scalar p.2)
      (ptr : base 9 = .ptr i)
      (rest : LivePath12 d cells (tickets.insert (d.base p) (markRow base .nil .nil .nil))
        (.ptr i) (row 1) last ps ids clean) :
      LivePath12 d cells tickets prev (.ptr i) last (p :: ps) (i :: ids) clean

theorem LivePath12.info {d cells tickets prev w last ps ids clean}
    (path : LivePath12 d cells tickets prev w last ps ids clean) :
    w = Arena.front ids .nil ∧ Arena.SpineAt 1 cells ids ∧ ids.length = ps.length ∧
    clean.keys = tickets.keys ∧ Barrier.projectN 6 clean = Barrier.projectN 6 tickets ∧
    ∀ k r, tickets.lookup k = some r → ∃ r', clean.lookup k = some r' ∧
      ∀ l : Fin 12, l ≠ 7 → l ≠ 8 → l ≠ 9 → r' l = r l := by
  induction path with
  | nil => exact ⟨rfl, trivial, rfl, rfl, rfl, fun _ r h => ⟨r, h, fun _ _ _ _ => rfl⟩⟩
  | @cons tickets prev i row base p ps ids last clean read ticket back rd x y ptr rest ih =>
    let s : Desk := ⟨Function.update (fun _ => .nil) 0 (.ptr (d.base p)), tickets⟩
    obtain ⟨_, _, keys, proj, same⟩ :=
      writeMarks12_runs s (f := ∅) (by change tickets = _; simp)
        (fun _ _ m => Finmap.notMem_empty m) (by simp [s]) rd
    obtain ⟨head, spine, len, k, pr, keep⟩ := ih
    refine ⟨rfl, ⟨⟨row, read, head⟩, spine⟩, congrArg Nat.succ len, k.trans keys, pr.trans proj, ?_⟩
    intro j r lookup
    obtain ⟨u, ru, su⟩ := same j r lookup
    obtain ⟨v, rv, sv⟩ := keep j u ru
    exact ⟨v, rv, fun l a b c => (sv l a b c).trans (su l a b c)⟩

theorem LivePath12.backward {d cells tickets prev w last ps ids clean}
    (path : LivePath12 d cells tickets prev w last ps ids clean)
    {f : Rows 12} (cellSub : ∀ i r, cells.lookup i = some r → f.lookup i = some r)
    (baseSub : ∀ i r, tickets.lookup i = some r → ∃ t, f.lookup i = some t ∧ t 0 = r 0 ∧ t 1 = r 1)
    {acc : List Point} (before : ScanBack12 f prev acc) :
    ScanBack12 f last (ps.reverse ++ acc) := by
  induction path generalizing acc with
  | nil => exact before
  | @cons tickets prev i row base p ps ids last clean read ticket back rd x y ptr rest ih =>
    obtain ⟨t, rt, tx, ty⟩ := baseSub _ _ rd
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply ih _ (.cons (cellSub _ _ read) ticket rt (tx.trans x) (ty.trans y) (back ▸ before))
    intro k r lookup
    by_cases e : k = d.base p
    · subst k; rw [Finmap.lookup_insert] at lookup
      obtain rfl := Option.some.inj lookup
      exact ⟨t, rt, tx.trans (markRow_other _ _ _ _ 0 (by decide) (by decide) (by decide)).symm,
        ty.trans (markRow_other _ _ _ _ 1 (by decide) (by decide) (by decide)).symm⟩
    · rw [Finmap.lookup_insert_of_ne _ e] at lookup; exact baseSub k r lookup

def scrubStep : Script 8 12 :=
  ops [.read 0 0 5, .read 0 1 0, .write 5 7 2, .write 5 8 2, .write 5 9 2]

def scrubLoop : Routine 8 12 := .repeatUntil (.equal 0 2) 6 (scrubStep.code 6)

theorem scrubLoop_runs {d cells tickets prev w last ps ids clean}
    (path : LivePath12 d cells tickets prev w last ps ids clean)
    (s : Desk) {f : Rows 12} (eq : s.heap = tickets ∪ f) (dis : tickets.Disjoint f)
    (sub : ∀ i r, cells.lookup i = some r → f.lookup i = some r)
    (cur : s.reg 0 = w) (zero : s.reg 2 = .nil) :
    ∃ t, scrubLoop.Runs s t (12 * ps.length + 1) s.size ∧ t.heap = clean ∪ f ∧
      clean.Disjoint f ∧ ∀ i, i ≠ 0 → i ≠ 5 → t.reg i = s.reg i := by
  induction path generalizing s with
  | nil =>
    have done_ : (Comparison.equal 0 2).target s = some true := by simp [Comparison.target, cur, zero]
    exact ⟨s, Routine.until_done done_, eq, dis, fun _ _ _ => rfl⟩
  | @cons tickets prev i row base p ps ids last clean read ticket back rd x y ptr rest ih =>
    have go : (Comparison.equal 0 2).target s = some false := by simp [Comparison.target, cur, zero]
    have r1 := sub i row read
    have cell : s.heap.lookup i = some row := by
      rw [eq, Finmap.lookup_union_right (fun m => dis i m (Finmap.mem_of_lookup_eq_some r1)), r1]
    have mem := Finmap.mem_of_lookup_eq_some rd
    have tk : s.heap.lookup (d.base p) = some base := by rw [eq, Finmap.lookup_union_left mem, rd]
    let next := tickets.insert (d.base p) (markRow base .nil .nil .nil)
    let u : Desk := ⟨Function.update (Function.update s.reg 5 (.ptr (d.base p))) 0 (row 1), next ∪ f⟩
    have ev : scrubStep.exec s = some u := by
      simp [scrubStep, ops, Script.exec, Atom.exec, Store.put, cur, cell, ticket, tk, zero, Finmap.insert_insert,
        u, next, markRow]
      rw [eq, rows_insert_union (dis _ mem)]
    obtain ⟨t, step, final, sep, keep⟩ :=
      ih u rfl (rows_disjoint_insert_left dis (dis _ mem)) (by simp [u]) (by simp [u, zero])
    have body := scrubStep.sound 6 ev
    have run := Routine.until_step go body.1 step
    refine ⟨t, run.mono ?_ ?_, final, sep, ?_⟩
    · simp only [scrubStep, ops, Script.cost, List.length_cons]; omega
    · rw [body.2]; simp
    · intro j n0 n5; rw [keep j n0 n5]; simp [u, n0, n5]


section LiveEdit

/-- Update an existing cell without allocating. -/
def putField (m : Rows 12) (i : ℕ) (k : Fin 12) (w : Word) :=
  m.insert i (Function.update ((m.lookup i).getD (fun _ => .nil)) k w)

theorem putField_read {m : Rows 12} {i r} (rd : m.lookup i = some r) (k : Fin 12) (w : Word) :
    (putField m i k w).lookup i = some (Function.update r k w) := by
  simp [putField, rd]

theorem putField_other {m : Rows 12} {i j : ℕ} (ne : j ≠ i) (k : Fin 12) (w : Word) :
    (putField m i k w).lookup j = m.lookup j := Finmap.lookup_insert_of_ne _ ne

theorem putField_keys {m : Rows 12} {i : ℕ} (mem : i ∈ m) (k : Fin 12) (w : Word) :
    (putField m i k w).keys = m.keys := by
  ext j; simp only [putField, Finmap.mem_keys, Finmap.mem_insert]
  exact or_iff_right_of_imp (fun e => e.symm ▸ mem)

theorem putField_mem {m : Rows 12} {i : ℕ} (mem : i ∈ m) {j : ℕ} {k : Fin 12} {w : Word} :
    i ∈ putField m j k w := Finmap.mem_insert.mpr (.inr mem)

def storeField (a : Fin 8) (k : Fin 12) (src : Fin 8) : Routine 8 12 :=
  ((ops [.write a k src] : Script 8 12).code 7)

theorem storeField_runs (u : Desk) {a i} (k : Fin 12) (src : Fin 8) {m f : Rows 12}
    (eq : u.heap = m ∪ f) (dis : m.Disjoint f) (arg : u.reg a = .ptr i) (mem : i ∈ m) :
    let m' := putField m i k (u.reg src)
    (storeField a k src).Runs u ⟨u.reg, m' ∪ f⟩ 2 u.size ∧ m'.Disjoint f ∧ m'.keys = m.keys := by
  intro m'
  obtain ⟨row, read⟩ := Finmap.mem_iff.mp mem
  have rd : u.heap.lookup i = some row := by rw [eq, Finmap.lookup_union_left mem, read]
  have ev : (ops [.write a k src] : Script 8 12).exec u = some ⟨u.reg, m' ∪ f⟩ := by
    simp [ops, Script.exec, Atom.exec, arg, rd, m', putField, read]
    rw [eq, rows_insert_union (dis _ mem)]
  exact ⟨((ops [.write a k src] : Script 8 12).sound 7 ev).1, rows_disjoint_insert_left dis (dis _ mem),
    putField_keys mem _ _⟩

/-- The header is the sentinel for a missing neighbor. -/
def neighbor (m : Rows 12) (w : Word) : Prop := w = .nil ∨ ∃ i ∈ m, w = .ptr i

def updateNeighbor (m : Rows 12) (header : ℕ) (w : Word) (headField cellField : Fin 12) (v : Word) :=
  match w with
  | .ptr i => putField m i cellField v
  | _ => putField m header headField v

def linkNeighbor (link : Fin 8) (headField cellField : Fin 12) (src : Fin 8) : Routine 8 12 :=
  .branch (.equal link 6) (storeField 0 headField src) (storeField link cellField src)

theorem linkNeighbor_runs (u : Desk) {header : ℕ} (link : Fin 8) (hf cf : Fin 12) (src : Fin 8)
    {m f : Rows 12} (eq : u.heap = m ∪ f) (dis : m.Disjoint f)
    (hd : u.reg 0 = .ptr header) (zero : u.reg 6 = .nil)
    (mem : header ∈ m) (ok : neighbor m (u.reg link)) :
    let m' := updateNeighbor m header (u.reg link) hf cf (u.reg src)
    (linkNeighbor link hf cf src).Runs u ⟨u.reg, m' ∪ f⟩ 3 u.size ∧ m'.Disjoint f ∧ m'.keys = m.keys := by
  dsimp only
  rcases ok with nil | ⟨i, hi, ptr⟩
  · have test : (Comparison.equal link 6).target u = some true := by simp [Comparison.target, nil, zero]
    obtain ⟨run, sep, keys⟩ := storeField_runs u hf src eq dis hd mem
    rw [nil]
    exact ⟨(Routine.branch_runs (Q := storeField link cf src) test run).mono le_rfl (max_self _).le, sep, keys⟩
  · have test : (Comparison.equal link 6).target u = some false := by simp [Comparison.target, ptr, zero]
    obtain ⟨run, sep, keys⟩ := storeField_runs u cf src eq dis ptr hi
    rw [ptr]
    exact ⟨(Routine.branch_runs (P := storeField 0 hf src) test run).mono le_rfl (max_self _).le, sep, keys⟩

/-- Register 2 points to the last descriptor or bucket preceding the
reverse scan chain on the metadata spine. Only a tail change edits it. -/
def linkBack12 : Routine 8 12 :=
  .seq 7 (linkNeighbor 5 1 2 4)
    (.branch (.equal 5 6) (storeField 2 2 4) (.skip 8 12))

def backRows (m : Rows 12) (head anchor : ℕ) (prev next : Word) :=
  let a := updateNeighbor m head next 1 2 prev
  if next = .nil then putField a anchor 2 prev else a

private theorem sameSize {m n f : Rows 12} {u : Desk} (eq : u.heap = m ∪ f) (keys : n.keys = m.keys) :
    (PointerMachine.Store.mk u.reg (n ∪ f)).size = u.size := by
  simp [Store.size, eq, Finmap.keys_union, keys]

theorem linkBack12_runs (u : Desk) {m f : Rows 12} {header anchor : ℕ}
    (eq : u.heap = m ∪ f) (dis : m.Disjoint f)
    (hd : u.reg 0 = .ptr header) (endPtr : u.reg 2 = .ptr anchor) (zero : u.reg 6 = .nil)
    (hm : header ∈ m) (am : anchor ∈ m) (ok : neighbor m (u.reg 5)) :
    let n := backRows m header anchor (u.reg 4) (u.reg 5)
    linkBack12.Runs u ⟨u.reg, n ∪ f⟩ 7 u.size ∧ n.Disjoint f ∧ n.keys = m.keys := by
  let a := updateNeighbor m header (u.reg 5) 1 2 (u.reg 4)
  let v : Desk := ⟨u.reg, a ∪ f⟩
  obtain ⟨run, sep, keys⟩ := linkNeighbor_runs u 5 1 2 4 eq dis hd zero hm ok
  have sz : v.size = u.size := sameSize eq keys
  dsimp only [backRows]
  by_cases e : u.reg 5 = .nil
  · rw [ite_eq_left e]
    have test : (Comparison.equal 5 6).target v = some true := by simp [Comparison.target, v, e, zero]
    have live : anchor ∈ a := Finmap.mem_keys.mp (keys.symm ▸ Finmap.mem_keys.mpr am)
    obtain ⟨step, sep', keys'⟩ := storeField_runs v 2 4 rfl sep endPtr live
    have br := Routine.branch_runs (Q := Routine.skip 8 12) test step
    exact ⟨(Routine.seq_runs 7 run br).mono (by decide) (by rw [sz]; simp), sep', keys'.trans keys⟩
  · rw [ite_eq_right e]
    have test : (Comparison.equal 5 6).target v = some false := by simp [Comparison.target, v, e, zero]
    have br := Routine.branch_runs (P := storeField 2 2 4) (Q := Routine.skip 8 12) test (Routine.skip_runs v)
    exact ⟨(Routine.seq_runs 7 run br).mono (by decide) (by rw [sz]; simp), sep, keys⟩

end LiveEdit


section Unlink
def readCell : Script 8 12 := ops [.read 1 9 3, .read 3 2 4, .read 3 1 5, .assignment (.clear 6)]
def clearCell : Script 8 12 := ops [.write 1 7 6, .write 1 8 6, .write 1 9 6]

def unlink12 : Routine 8 12 :=
  .seq 7 (readCell.code 7) (.seq 7 (linkNeighbor 4 0 1 5)
    (.seq 7 linkBack12 (.seq 7 (Barrier.freeReg 3) (clearCell.code 7))))

def unlinked (m : Rows 12) (header anchor cell : ℕ) (prev next : Word) :=
  (backRows (updateNeighbor m header prev 0 1 next) header anchor prev next).erase cell

theorem unlink12_runs (u : Desk) {m tickets frame : Rows 12} {header anchor ticket cell : ℕ} {r row}
    (eq : u.heap = m ∪ (tickets ∪ frame)) (sep : m.Disjoint (tickets ∪ frame)) (tf : tickets.Disjoint frame)
    (hd : u.reg 0 = .ptr header) (arg : u.reg 1 = .ptr ticket) (endPtr : u.reg 2 = .ptr anchor)
    (hm : header ∈ m) (am : anchor ∈ m)
    (read : tickets.lookup ticket = some r) (back : r 9 = .ptr cell) (rd : m.lookup cell = some row)
    (prev : neighbor m (row 2)) (next : neighbor m (row 1)) :
    let n := unlinked m header anchor cell (row 2) (row 1)
    let ts := tickets.insert ticket (markRow r .nil .nil .nil)
    ∃ v, unlink12.Runs u v 32 u.size ∧ v.heap = n ∪ (ts ∪ frame) ∧
      n.Disjoint (ts ∪ frame) ∧ ts.Disjoint frame ∧ n.keys = m.keys.erase cell ∧ ts.keys = tickets.keys ∧
      n.keys.card + 1 = m.keys.card ∧ Barrier.projectN 6 ts = Barrier.projectN 6 tickets ∧
      v.reg 0 = u.reg 0 ∧ v.reg 1 = u.reg 1 ∧ v.reg 2 = u.reg 2 ∧ v.reg 7 = u.reg 7 := by
  intro n ts
  have hit := Finmap.mem_of_lookup_eq_some read
  have cm := Finmap.mem_of_lookup_eq_some rd
  have hit' : ticket ∈ tickets ∪ frame := Finmap.mem_union.mpr (.inl hit)
  have tk : u.heap.lookup ticket = some r := by
    rw [eq, Finmap.lookup_union_right (fun h => sep _ h hit'), Finmap.lookup_union_left hit, read]
  have cr : u.heap.lookup cell = some row := by rw [eq, Finmap.lookup_union_left cm, rd]
  let x := (((u.put 3 (.ptr cell)).put 4 (row 2)).put 5 (row 1)).put 6 .nil
  have ev : readCell.exec u = some x := by
    simp [readCell, ops, Script.exec, Atom.exec, Assignment.eval, x, Store.put, arg, tk, back, cr]
  have init := (readCell.sound 7 ev).1
  let a := updateNeighbor m header (row 2) 0 1 (row 1)
  have x0 : x.reg 0 = .ptr header := by simp [x, Store.put, hd]
  have x2 : x.reg 2 = .ptr anchor := by simp [x, Store.put, endPtr]
  have x4 : x.reg 4 = row 2 := by simp [x, Store.put]
  have x5 : x.reg 5 = row 1 := by simp [x, Store.put]
  have x6 : x.reg 6 = .nil := by simp [x, Store.put]
  obtain ⟨left, af, ak⟩ := linkNeighbor_runs x 4 0 1 5 eq sep x0 x6 hm (x4.symm ▸ prev)
  rw [x4, x5] at left af ak
  have inc {i} (mi : i ∈ m) : i ∈ a := Finmap.mem_keys.mp (ak.symm ▸ Finmap.mem_keys.mpr mi)
  have nxt : neighbor a (row 1) := next.imp_right fun ⟨i, mi, e⟩ => ⟨i, inc mi, e⟩
  let y : Desk := ⟨x.reg, a ∪ (tickets ∪ frame)⟩
  obtain ⟨right, bf, bk⟩ := linkBack12_runs y rfl af x0 x2 x6 (inc hm) (inc am) (x5.symm ▸ nxt)
  let b := backRows a header anchor (row 2) (row 1)
  have y4 : y.reg 4 = row 2 := x4
  have y5 : y.reg 5 = row 1 := x5
  rw [y4, y5] at right bf bk
  have keys : b.keys = m.keys := bk.trans ak
  have live : cell ∈ b := Finmap.mem_keys.mp (keys.symm ▸ Finmap.mem_keys.mpr cm)
  let z : Desk := ⟨x.reg, b ∪ (tickets ∪ frame)⟩
  have free := Barrier.freeReg_runs z 3 (g := cell) (by simp [z, x, Store.put])
    (Finmap.mem_union.mpr (.inl live))
  have nk : n.keys = m.keys.erase cell := by change (b.erase cell).keys = _; rw [Finmap.keys_erase, keys]
  have nf : n.Disjoint (tickets ∪ frame) := fun i mi => bf i (Finmap.mem_erase.mp mi).2
  have nout : z.heap.erase cell = n ∪ (tickets ∪ frame) := rows_erase_union (bf _ live)
  let w : Desk := ⟨x.reg, n ∪ (tickets ∪ frame)⟩
  rw [nout] at free
  have wr : w.heap.lookup ticket = some r := by
    change (n ∪ (tickets ∪ frame)).lookup ticket = _
    rw [Finmap.lookup_union_right (fun h => nf _ h hit'), Finmap.lookup_union_left hit, read]
  have nt : ticket ∉ n := fun h => nf _ h hit'
  have tt : ticket ∉ frame := tf _ hit
  have sub : ∀ r', (n ∪ (tickets ∪ frame)).insert ticket r' = n ∪ (tickets.insert ticket r' ∪ frame) := by
    intro r'
    rw [rows_union_comm nf, rows_insert_union nt, ← rows_insert_union tt]
    exact rows_union_comm (rows_disjoint_insert_left (rows_disjoint_comm nf) nt)
  let v : Desk := ⟨x.reg, n ∪ (ts ∪ frame)⟩
  have w1 : w.reg 1 = .ptr ticket := by simp [w, x, Store.put, arg]
  have w6 : w.reg 6 = .nil := x6
  have output : clearCell.exec w = some v := by
    simp [clearCell, ops, Script.exec, Atom.exec, w1, w6, wr, Finmap.insert_insert]
    rw [show w.heap = n ∪ (tickets ∪ frame) from rfl, sub]; rfl
  have step := (clearCell.sound 7 output).1
  have run := Routine.seq_runs 7 init (Routine.seq_runs 7 left
    (Routine.seq_runs 7 right (Routine.seq_runs 7 free step)))
  have ntf : n.Disjoint (ts ∪ frame) := rows_disjoint_union_right.mpr
    ⟨rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm (rows_disjoint_union_right.mp nf).1) nt),
      (rows_disjoint_union_right.mp nf).2⟩
  refine ⟨v, run.mono ?_ ?_, rfl, ntf, rows_disjoint_insert_left tf tt, nk, ?_, ?_, ?_,
    by simp [v, x, Store.put], by simp [v, x, Store.put], by simp [v, x, Store.put], by simp [v, x, Store.put]⟩
  · simp only [readCell, clearCell, ops, Script.cost]; omega
  · have sx : x.size = u.size := rfl
    have sy : y.size = u.size := sameSize (u := x) eq ak
    have sz : z.size = u.size := sameSize (u := x) eq keys
    have sw : w.size ≤ z.size := free.output_size
    change max u.size (max x.size (max y.size (max z.size w.size))) ≤ _
    omega
  · ext i; simp only [ts, Finmap.mem_keys, Finmap.mem_insert]
    exact or_iff_right_of_imp (fun e => e.symm ▸ hit)
  · rw [nk, Finset.card_erase_add_one (Finmap.mem_keys.mpr cm)]
  · apply Finmap.ext_lookup; intro i
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    by_cases e : i = ticket
    · subst i; rw [read, show ts.lookup ticket = some _ from Finmap.lookup_insert _]
      simp only [Option.map_some, Option.some.injEq]
      funext k
      exact markRow_other _ _ _ _ (Fin.castAdd 6 k)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
    · rw [show ts.lookup i = tickets.lookup i from Finmap.lookup_insert_of_ne _ e]
end Unlink


section Link

/-- Inputs are header, ticket, end of metadata, handle (6) and slot (7).
The new scan cell is prepended, so the blocks selected by a carry form a
prefix of the scan. -/
def initCell : Script 8 12 :=
  ops [.read 0 0 5, .write 4 0 1, .write 4 1 5, .write 0 0 4,
    .write 1 7 6, .write 1 8 7, .write 1 9 4, .assignment (.clear 6)]

def link12 : Routine 8 12 :=
  .seq 7 (Barrier.allocReg 4) (.seq 7 (initCell.code 7) linkBack12)

def linked (m : Rows 12) (header anchor ticket cell : ℕ) (next : Word) :=
  backRows (putField (m.insert cell (pairRow (.ptr ticket, next) .nil)) header 0 (.ptr cell))
    header anchor (.ptr cell) next

theorem link12_runs (u : Desk) {m tickets frame : Rows 12} {header anchor ticket : ℕ} {r row}
    (eq : u.heap = m ∪ (tickets ∪ frame)) (sep : m.Disjoint (tickets ∪ frame)) (tf : tickets.Disjoint frame)
    (hd : u.reg 0 = .ptr header) (arg : u.reg 1 = .ptr ticket) (endPtr : u.reg 2 = .ptr anchor)
    (headRead : m.lookup header = some row) (am : anchor ∈ m)
    (read : tickets.lookup ticket = some r) (next : neighbor m (row 0)) :
    let cell := u.heap.keys.sup Nat.succ
    let n := linked m header anchor ticket cell (row 0)
    let ts := tickets.insert ticket (markRow r (u.reg 6) (u.reg 7) (.ptr cell))
    ∃ v, link12.Runs u v 26 (u.size + 1) ∧ v.heap = n ∪ (ts ∪ frame) ∧
      n.Disjoint (ts ∪ frame) ∧ ts.Disjoint frame ∧ n.keys = insert cell m.keys ∧ ts.keys = tickets.keys ∧
      n.keys.card = m.keys.card + 1 ∧ Barrier.projectN 6 ts = Barrier.projectN 6 tickets ∧
      v.reg 4 = .ptr cell ∧ v.reg 0 = u.reg 0 ∧ v.reg 1 = u.reg 1 ∧ v.reg 2 = u.reg 2 ∧ v.reg 3 = u.reg 3 ∧ v.reg 7 = u.reg 7 ∧
      v.reg 5 = row 0 ∧ v.reg 6 = .nil := by
  intro cell n ts
  have hm := Finmap.mem_of_lookup_eq_some headRead
  have hit := Finmap.mem_of_lookup_eq_some read
  have hit' : ticket ∈ tickets ∪ frame := Finmap.mem_union.mpr (.inl hit)
  have fresh : cell ∉ u.heap.keys := fresh_notMem _
  have free : cell ∉ m ∪ (tickets ∪ frame) := eq ▸ Finmap.mem_keys.not.mp fresh
  have nm : cell ∉ m := fun h => free (Finmap.mem_union.mpr (.inl h))
  have nf : cell ∉ tickets ∪ frame := fun h => free (Finmap.mem_union.mpr (.inr h))
  have nt : ticket ∉ m := fun h => sep _ h hit'
  have nc : ticket ≠ cell := fun e => nf (e ▸ hit')
  have nh : header ≠ cell := fun e => nm (e ▸ hm)
  have th : ticket ≠ header := fun e => nt (e.symm ▸ hm)
  have tk : u.heap.lookup ticket = some r := by
    rw [eq, Finmap.lookup_union_right nt, Finmap.lookup_union_left hit, read]
  have hr : u.heap.lookup header = some row := by rw [eq, Finmap.lookup_union_left hm, headRead]
  let x : Desk := ⟨Function.update u.reg 4 (.ptr cell), u.heap.insert cell (fun _ => .nil)⟩
  let cr := pairRow (.ptr ticket, row 0) .nil
  let a := putField (m.insert cell cr) header 0 (.ptr cell)
  have ak : a.keys = insert cell m.keys := by
    rw [show a = _ from rfl, putField_keys (Finmap.mem_insert.mpr (.inr hm))]
    ext i; simp [Finmap.mem_keys]
  have da : a.Disjoint (tickets ∪ frame) :=
    rows_disjoint_insert_left (rows_disjoint_insert_left sep nf) (sep _ hm)
  have ta : ticket ∉ a := fun h => da _ h hit'
  have dt : ts.Disjoint frame := rows_disjoint_insert_left tf (tf _ hit)
  have dat : a.Disjoint (ts ∪ frame) := rows_disjoint_union_right.mpr
    ⟨rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm (rows_disjoint_union_right.mp da).1) ta),
      (rows_disjoint_union_right.mp da).2⟩
  have upd : ∀ r', (a ∪ (tickets ∪ frame)).insert ticket r' = a ∪ (tickets.insert ticket r' ∪ frame) := by
    intro r'
    rw [rows_union_comm da, rows_insert_union ta, ← rows_insert_union (tf _ hit)]
    exact rows_union_comm (rows_disjoint_insert_left (rows_disjoint_comm da) ta)
  have rowEq : a = (m.insert cell cr).insert header (Function.update row 0 (.ptr cell)) := by
    unfold a putField
    rw [Finmap.lookup_insert_of_ne _ nh, headRead]; rfl
  have heap : (u.heap.insert cell cr).insert header (Function.update row 0 (.ptr cell)) =
      a ∪ (tickets ∪ frame) := by rw [eq, rows_insert_union nf, rows_insert_union (sep _ hm), rowEq]
  let y : Desk := ⟨Function.update (Function.update x.reg 5 (row 0)) 6 .nil, a ∪ (ts ∪ frame)⟩
  have ev : initCell.exec x = some y := by
    have repr : cr = Function.update (Function.update (fun _ => .nil) 0 (.ptr ticket)) 1 (row 0) := by
      funext i; fin_cases i <;> simp [cr, pairRow]
    rw [repr] at heap
    have tk' : (a ∪ (tickets ∪ frame)).lookup ticket = some r := by
      rw [Finmap.lookup_union_right ta, Finmap.lookup_union_left hit, read]
    simp [initCell, ops, Script.exec, Atom.exec, Assignment.eval, x, Store.put, hd, arg, nh, hr,
      tk', Finmap.insert_insert, Finmap.lookup_insert_of_ne, heap, y]
    rw [upd]; rfl
  have inc {i : ℕ} (live : i ∈ m) : i ∈ a := by
    rw [← Finmap.mem_keys, ak]; exact Finset.mem_insert_of_mem (Finmap.mem_keys.mpr live)
  have nxt : neighbor a (row 0) := next.imp_right fun ⟨i, mi, e⟩ => ⟨i, inc mi, e⟩
  have y5 : y.reg 5 = row 0 := by simp [y]
  have y4 : y.reg 4 = .ptr cell := by simp [y, x]
  obtain ⟨run, dis, keys⟩ := linkBack12_runs y rfl dat
    (by simp [y, x, hd]) (by simp [y, x, endPtr]) (by simp [y]) (inc hm) (inc am) (y5.symm ▸ nxt)
  rw [y4, y5] at run dis keys
  have init := initCell.sound 7 ev
  have step := Routine.seq_runs 7 (Barrier.allocReg_runs u 4) (Routine.seq_runs 7 init.1 run)
  have size : n.keys = insert cell m.keys := keys.trans ak
  refine ⟨_, step.mono ?_ ?_, rfl, dis, dt, size, ?_, ?_, ?_, y4,
    by simp [y, x], by simp [y, x], by simp [y, x], by simp [y, x], by simp [y,x], y5, by simp [y]⟩
  · simp only [initCell, ops, Script.cost]; omega
  · have bound : x.size ≤ u.size + 1 := (Barrier.allocReg_runs u 4).output_size
    have : y.size = x.size := init.2
    omega
  · ext i; simp only [ts, Finmap.mem_keys, Finmap.mem_insert]
    exact or_iff_right_of_imp (fun e => e.symm ▸ hit)
  · rw [size, Finset.card_insert_of_notMem (Finmap.mem_keys.not.mpr nm)]
  · apply Finmap.ext_lookup; intro i
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    by_cases e : i = ticket
    · subst i; rw [read, show ts.lookup ticket = some _ from Finmap.lookup_insert _]
      simp only [Option.map_some, Option.some.injEq]
      funext k
      exact markRow_other _ _ _ _ (Fin.castAdd 6 k)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
    · rw [show ts.lookup i = tickets.lookup i from Finmap.lookup_insert_of_ne _ e]
end Link


section Owners

/-- A carry consumes an initial segment of ranks. The scan was prepended
on insertion, so hidden vertices interleaved with visible ones move too. -/
inductive OwnerPrefix (m : Rows 12) (rank target : ℕ) :
    Rows 12 → Word → List ℕ → Rows 12 → Prop
  | nil {ts} : OwnerPrefix m rank target ts .nil [] ts
  | stop {ts i cell tk row slot r k}
      (read : m.lookup i = some cell) (ticket : cell 0 = .ptr tk)
      (rd : ts.lookup tk = some row) (own : row 8 = .ptr slot)
      (link : m.lookup slot = some r) (level : r 6 = .scalar (k : ℕ)) (later : rank ≤ k) :
      OwnerPrefix m rank target ts (.ptr i) [] ts
  | step {ts i cell tk row slot r k ids out}
      (read : m.lookup i = some cell) (ticket : cell 0 = .ptr tk)
      (rd : ts.lookup tk = some row) (own : row 8 = .ptr slot)
      (link : m.lookup slot = some r) (level : r 6 = .scalar (k : ℕ)) (earlier : k < rank)
      (tail : OwnerPrefix m rank target (putField ts tk 8 (.ptr target)) (cell 1) ids out) :
      OwnerPrefix m rank target ts (.ptr i) (tk :: ids) out

theorem OwnerPrefix.effects {m rank target a w ids b} (h : OwnerPrefix m rank target a w ids b) :
    b.keys = a.keys ∧ Barrier.projectN 6 b = Barrier.projectN 6 a ∧
    ∀ i r, a.lookup i = some r → b.lookup i =
      some (if i ∈ ids then Function.update r 8 (.ptr target) else r) := by
  induction h with
  | nil | stop => exact ⟨rfl, rfl, by simp⟩
  | @step ts _ _ tk row _ _ _ ids out _ _ rd _ _ _ _ _ ih =>
    have new := putField_read rd 8 (.ptr target)
    refine ⟨ih.1.trans (putField_keys (Finmap.mem_of_lookup_eq_some rd) _ _), ?_, ?_⟩
    · rw [ih.2.1]
      apply Finmap.ext_lookup; intro i
      rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
      by_cases e : i = tk
      · subst i; rw [rd, new]; simp only [Option.map_some, Option.some.injEq]
        funext k
        have ne : Fin.castAdd 6 k ≠ 8 := by intro h; have := congrArg Fin.val h; simp at this; omega
        exact Function.update_of_ne ne ..
      · rw [putField_other e]
    · intro i r h
      by_cases e : i = tk
      · subst i
        have er := Option.some.inj (h.symm.trans rd)
        subst r
        rw [ih.2.2 _ _ new]; simp
      · rw [ih.2.2 _ _ ((putField_other e _ _).trans h)]
        simp [e]

def ownerRead : Script 8 12 :=
  ops [.read 0 0 4, .read 4 8 5, .read 5 6 5]
def ownerMove : Script 8 12 := ops [.write 4 8 1, .read 0 1 0]
def ownerStop : Script 8 12 := ops [.assignment (.clear 0)]
def ownerStep : Routine 8 12 :=
  .seq 7 (ownerRead.code 7) (.branch (.less 5 2) (ownerMove.code 7) (ownerStop.code 7))
def moveOwners12 : Routine 8 12 := .repeatUntil (.equal 0 3) 7 ownerStep

private theorem ownerRead_runs (u : Desk) {ts m f : Rows 12} {i cell tk row slot r} {k : ℕ}
    (eq : u.heap = ts ∪ (m ∪ f)) (sep : ts.Disjoint (m ∪ f)) (arg : u.reg 0 = .ptr i)
    (read : m.lookup i = some cell) (ticket : cell 0 = .ptr tk)
    (rd : ts.lookup tk = some row) (own : row 8 = .ptr slot)
    (link : m.lookup slot = some r) (level : r 6 = .scalar k) :
    let v := (u.put 4 (.ptr tk)).put 5 (.scalar k)
    (ownerRead.code 7).Runs u v 6 u.size ∧ u.heap.lookup tk = some row ∧ u.heap.lookup i = some cell := by
  have sub (j rr) (look : m.lookup j = some rr) : u.heap.lookup j = some rr := by
    have live := Finmap.mem_of_lookup_eq_some look
    rw [eq, Finmap.lookup_union_right (fun h => sep _ h (Finmap.mem_union.mpr (.inl live))),
      Finmap.lookup_union_left live, look]
  have tkRead : u.heap.lookup tk = some row := by rw [eq, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  refine ⟨(ownerRead.sound 7 ?_).1, tkRead, sub _ _ read⟩
  simp [ownerRead, ops, Script.exec, Atom.exec, Store.put, arg, sub _ _ read, ticket, tkRead, own, sub _ _ link, level]

theorem moveOwners12_runs {m rank target a w ids b} (h : OwnerPrefix m rank target a w ids b)
    (u : Desk) {f : Rows 12} (eq : u.heap = a ∪ (m ∪ f)) (sep : a.Disjoint (m ∪ f))
    (cur : u.reg 0 = w) (dest : u.reg 1 = .ptr target) (bound : u.reg 2 = .scalar rank) (zero : u.reg 3 = .nil) :
    ∃ t, moveOwners12.Runs u t (16 * ids.length + 16) u.size ∧ t.heap = b ∪ (m ∪ f) ∧
      b.Disjoint (m ∪ f) ∧ t.reg 0 = .nil ∧
      ∀ i : Fin 8, i ≠ 0 → i ≠ 4 → i ≠ 5 → t.reg i = u.reg i := by
  induction h generalizing u with
  | nil =>
    have test : (Comparison.equal 0 3).target u = some true := by simp [Comparison.target, cur, zero]
    exact ⟨u, (Routine.until_done (reg := 7) (body := ownerStep) test).mono (by decide) le_rfl,
      eq, sep, cur, fun _ _ _ _ => rfl⟩
  | @stop ts i cell tk row slot r k read ticket rd own link level later =>
    obtain ⟨load, _, _⟩ := ownerRead_runs u eq sep cur read ticket rd own link level
    let v := (u.put 4 (.ptr tk)).put 5 (.scalar k)
    have go : (Comparison.equal 0 3).target u = some false := by simp [Comparison.target, cur, zero]
    have test : (Comparison.less 5 2).target v = some false := by
      simp [Comparison.target, v, Store.put, bound, later]
    let z := v.put 0 .nil
    have ev : ownerStop.exec v = some z := rfl
    have stop := Routine.branch_runs (P := ownerMove.code 7) test (ownerStop.sound 7 ev).1
    have done_ : (Comparison.equal 0 3).target z = some true := by simp [Comparison.target, z, v, Store.put, zero]
    have step := Routine.until_step (reg := 7) go (Routine.seq_runs 7 load stop) (Routine.until_done done_)
    refine ⟨z, step.mono ?_ ?_, eq, sep, by simp [z, Store.put], ?_⟩
    · simp [ownerStop, ops, Script.cost]
    · have sv : v.size = u.size := rfl
      have sz : z.size = u.size := rfl
      omega
    · intro j n0 n4 n5; simp [z, v, Store.put, n0, n4, n5]
  | @step ts i cell tk row slot r k ids out read ticket rd own link level earlier _ ih =>
    obtain ⟨load, rt, rc⟩ := ownerRead_runs u eq sep cur read ticket rd own link level
    let v := (u.put 4 (.ptr tk)).put 5 (.scalar k)
    have go : (Comparison.equal 0 3).target u = some false := by simp [Comparison.target, cur, zero]
    have test : (Comparison.less 5 2).target v = some true := by
      simp [Comparison.target, v, Store.put, bound, earlier]
    let ts' := putField ts tk 8 (.ptr target)
    let z : Desk := ⟨Function.update v.reg 0 (cell 1), ts' ∪ (m ∪ f)⟩
    have nf := sep _ (Finmap.mem_of_lookup_eq_some rd)
    have ne : i ≠ tk := fun e => nf (Finmap.mem_union.mpr (.inl (e ▸ Finmap.mem_of_lookup_eq_some read)))
    have ev : ownerMove.exec v = some z := by
      simp [ownerMove, ops, Script.exec, Atom.exec, v, Store.put, cur, dest, rt,
        Finmap.lookup_insert_of_ne _ ne, rc, z, ts', putField, rd]
      rw [eq, rows_insert_union nf]
    have move := Routine.branch_runs (Q := ownerStop.code 7) test (ownerMove.sound 7 ev).1
    obtain ⟨t, loop, heap, dis, nil, keep⟩ := ih z rfl (rows_disjoint_insert_left sep nf)
      (by simp [z]) (by simp [z, v, Store.put, dest]) (by simp [z, v, Store.put, bound]) (by simp [z, v, Store.put, zero])
    have step := Routine.until_step go (Routine.seq_runs 7 load move) loop
    refine ⟨t, step.mono ?_ ?_, heap, dis, nil, ?_⟩
    · simp only [ownerMove, ops, Script.cost, List.length_cons]; omega
    · have sv : v.size = u.size := rfl
      have sz : z.size = v.size := (ownerMove.sound 7 ev).2
      omega
    · intro j n0 n4 n5; rw [keep j n0 n4 n5]; simp [z, v, Store.put, n0, n4, n5]
end Owners


section Collection
open PrimaryChunkDLL Kinetic Parametric Parametric.Outer.Catalog IntervalTree Sentinels.Symbolic PolyPage

variable {j : ℕ} {M : PhysMerger} {J : PhysJoinDelete M} {b : TicketBook}
  {tk : ℕ → ℕ} {tickets : Rows 12}

def Slot.operand (v : Slot j) : Operand :=
  ⟨v.addr, v.root, v.handle, v.hist, v.live, v.weight, v.phi, v.blockRows⟩

def slotHead (xs : List (Slot j)) := queueHead (xs.map Slot.operand)
def scanMass (xs : List (Slot j)) := (xs.map Slot.weight).sum
def goneIds (b : TicketBook) (xs : List (Slot j)) :=
  xs.flatMap (fun v => v.chunks.flatten.map b.tag)

/-- The queue descriptors and the J heaps are kept while their old chunk
trees are consumed. The field-11 links are also the input to joinGroup12. -/
inductive RetireQueue (J : PhysJoinDelete M) (b : TicketBook) (tk : ℕ → ℕ)
    (keys : Finset ℕ) (f : Rows 12) : List (Slot j) → Rows 12 → Prop
  | nil : RetireQueue J b tk keys f [] ∅
  | cons {x xs a r} (stored : Slot.Stored J b tk keys x)
      (read : f.lookup x.addr = some r) (rb : r 1 = x.rb) (head : r 3 = x.first)
      (tail : r 4 = x.last) (next : r 11 = slotHead xs)
      (sep : x.chunkRows.Disjoint a) (rest : RetireQueue J b tk keys f xs a) :
      RetireQueue J b tk keys f (x :: xs) (x.chunkRows ∪ a)

def collectRead : Script 48 12 :=
  ops [.read 20 1 0, .read 20 3 1, .read 20 4 2, .read 20 11 20]
def collectStep12 : Routine 48 12 := .seq 44 (collectRead.code 44) retireTree12
def collectRank12 : Routine 48 12 := .repeatUntil (.equal 20 4) 44 collectStep12

theorem collectRank12_runs {xs : List (Slot j)} {o a f frozen : Rows 12} {cs gone}
    (q : RetireQueue J b tk tickets.keys f xs o) (u : EditStore)
    (eq : u.heap = a ∪ (o ∪ f)) (dis : a.Disjoint (o ∪ f)) (ofr : o.Disjoint f)
    (acc : Retiring tk b tickets frozen a u cs gone)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (cur : u.reg 20 = slotHead xs) (zero : u.reg 4 = .nil) :
    ∃ t c, collectRank12.Runs u t (180 * scanMass xs + 1) (u.size + (goneIds b xs).length) ∧
      t.heap = c ∪ f ∧ c.Disjoint f ∧ c.keys.card = a.keys.card + (goneIds b xs).length ∧
      Retiring tk b tickets frozen c t cs (gone ++ goneIds b xs) ∧
      t.reg 3 = u.reg 3 ∧ t.reg 4 = .nil ∧ t.reg 20 = .nil := by
  induction q generalizing u a gone with
  | nil =>
    have test : (Comparison.equal 20 4).target u = some true := by
      simp [Comparison.target, cur, zero, slotHead, queueHead]
    simp only [Finmap.empty_union] at eq dis
    simp only [scanMass, List.map_nil, List.sum_nil, goneIds, List.flatMap_nil, List.length_nil,
      Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.append_nil]
    exact ⟨u, a, Routine.until_done test, eq, dis, rfl, acc, rfl, zero, cur⟩
  | @cons x xs rest row stored read rb head tail next sep _ ih =>
    have go : (Comparison.equal 20 4).target u = some false := by
      simp [Comparison.target, cur, zero, slotHead, queueHead]
    have m := Finmap.mem_of_lookup_eq_some read
    have rd : u.heap.lookup x.addr = some row := by
      rw [eq, Finmap.lookup_union_right (fun h => dis _ h (Finmap.mem_union.mpr (.inr m))),
        Finmap.lookup_union_right (fun h => ofr _ h m), read]
    let v := (((u.put 0 x.rb).put 1 x.first).put 2 x.last).put 20 (slotHead xs)
    have ev : collectRead.exec u = some v := by
      simp [collectRead, ops, Script.exec, Atom.exec, Store.put, cur, slotHead, queueHead, Slot.operand, rd, rb, head, tail, next, v]
    have load := (collectRead.sound 44 ev).1
    obtain ⟨block, tree, flat, pos, hist⟩ := stored
    have dom : ∀ q ∈ x.chunks.flatten, q ∈ b.domain := by
      rw [flat]; intro p h
      exact (hist p (J.live_sub_hist block (upperVertices_subset _ (mem_upperChain.mp h)))).1
    have old : EditTree tk b tickets x.chunkRows v x.chunks := by
      simp [EditTree, v, Store.put, tree]
    have av : Retiring tk b tickets frozen a v cs gone := by
      obtain ⟨⟨order, pool⟩, ⟨ids, calls⟩, sub, ⟨accIds, list, outside⟩, valid⟩ := acc
      exact ⟨⟨order, by simpa [v, Store.put] using pool⟩, ⟨ids, by simpa [v, Store.put] using calls⟩,
        sub, ⟨accIds, by simpa [v, Store.put] using list, outside⟩, valid⟩
    obtain ⟨xf, rf⟩ := rows_disjoint_union_left.mp ofr
    rw [rows_union_assoc x.chunkRows] at eq dis
    obtain ⟨w, c, step, out, cf, size, acc', keep⟩ :=
      retireTree12_runs v eq dis (rows_disjoint_union_right.mpr ⟨sep, xf⟩) old av pts dom (by simp [v, Store.put, zero])
    have k20 : w.reg 20 = slotHead xs := (keep 20 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by simp [v, Store.put])
    have k4 : w.reg 4 = .nil := (keep 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by simp [v, Store.put, zero])
    obtain ⟨t, c', loop, final, dis', count, acc'', width, nil, end_⟩ := ih w out cf rf acc' k20 k4
    have run := Routine.until_step go (Routine.seq_runs 44 load step) loop
    have len : (x.chunks.flatten.map b.tag).length = totalPts x.chunks := by
      rw [List.length_map, List.length_flatten, totalPts]
    have goneEq : goneIds b (x :: xs) = x.chunks.flatten.map b.tag ++ goneIds b xs := rfl
    rw [goneEq, List.length_append, len, ← List.append_assoc]
    refine ⟨t, c', run.mono ?_ ?_, final, dis', by omega, acc'', ?_, nil, end_⟩
    · have n : totalPts x.chunks ≤ x.weight := by
        rw [totalPts, ← List.length_flatten, flat]
        exact (ChainTree.chain_size x.live).trans ((Finset.card_le_card (J.live_sub_hist block)).trans
          (J.hist_le_weight block))
      have k := tree.card_eq
      change _ ≤ 180 * (x.weight + scanMass xs) + 1
      simp only [collectRead, ops, Script.cost]
      omega
    · have sz : v.size = u.size := rfl
      have := step.output_size
      omega
    · exact width.trans ((keep 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by simp [v, Store.put]))

theorem goneIds_eq {xs : List (Slot j)} {z : Promotion} (b : TicketBook)
    (align : xs.map Slot.chunks = z.old.map (List.map Piece.points)) :
    goneIds b xs = Maintenance.retiredHandles b.tag z := by
  have h : goneIds b xs = (xs.map Slot.chunks).flatMap fun cs => cs.flatten.map b.tag := by
    simp [goneIds, List.flatMap_def, Function.comp_def]
  rw [h, align]
  simp [Maintenance.retiredHandles, List.flatMap_def, List.map_flatten, Function.comp_def]
end Collection


section Absorb
open Kinetic PrimaryChunkDLL Parametric Parametric.Outer.Catalog IntervalTree Sentinels.Symbolic PolyPage
variable {j : ℕ} {M : PhysMerger} {J : PhysJoinDelete M} {b : TicketBook}
  {tk : ℕ → ℕ} {tickets : Rows 12} {d : JoinDelete.Physical.Directory} {U : Finset Point}

theorem queueReleased {xs : List Operand} {z : Operand} {cells f g : Rows 12}
    (changed : QueueChange (cells ∪ f) xs g [z]) (nodes : queueCells g [z])
    (dis : cells.Disjoint f) (keys : cells.keys = (queueIds xs).toFinset) (nd : (queueIds xs).Nodup) :
    g.erase z.addr = f := by
  have hz : z.addr ∈ cells := by
    rw [← Finmap.mem_keys, keys, List.mem_toFinset]
    exact changed.sub (.head _)
  have mem := Finmap.mem_keys.mpr (nodes.mem (i := z.addr) (.head _))
  have size := changed.count
  rw [rows_union_card dis, keys, List.toFinset_card_of_nodup nd, queueIds, List.length_map,
    List.length_singleton] at size
  have sub (i : ℕ) (m : i ∈ f) : (g.erase z.addr).lookup i = f.lookup i := by
    have n : i ∉ cells := fun h => dis _ h m
    have ne : i ≠ z.addr := fun e => n (e.symm ▸ hz)
    have no : i ∉ queueIds xs := fun h => n (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr h))
    rw [Finmap.lookup_erase_ne ne, changed.same i no, Finmap.lookup_union_right n]
  have same : f.keys = (g.erase z.addr).keys := by
    apply Finset.eq_of_subset_of_card_le
    · intro i m
      obtain ⟨r, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
      exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ((sub _ (Finmap.mem_keys.mp m)).trans rd))
    · rw [Finmap.keys_erase]; have := Finset.card_erase_add_one mem; omega
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · exact sub i m
  · have no : i ∉ g.erase z.addr := fun h => m (Finmap.mem_keys.mp (same.symm ▸ Finmap.mem_keys.mpr h))
    rw [Finmap.lookup_eq_none.mpr m, Finmap.lookup_eq_none.mpr no]

variable (J)

abbrev RankRegs (J : PhysJoinDelete M) := PairRegs J + 48
abbrev RankStore (J : PhysJoinDelete M) := PointerMachine.Store (RankRegs J) 12
def rankBank : Fin 48 ↪ Fin (RankRegs J) :=
  ⟨Fin.natAdd (PairRegs J), by intro i k e; simpa [Fin.ext_iff] using e⟩
def rankSide (i : Fin 8) : Fin (RankRegs J) := Fin.castAdd 48 (side J i)
abbrev journalOf (s : RankStore J) := RegisterMap.gather (rankBank J) s

@[simp] theorem rank_ne_side (i k) : rankBank J i ≠ rankSide J k := by
  intro e; have := congrArg Fin.val e; simp [rankBank, rankSide, side, PairRegs] at this; omega
@[simp] theorem side_ne_rank (k i) : rankSide J k ≠ rankBank J i := (rank_ne_side J i k).symm

def absorbRead : Script (RankRegs J) 12 := ops [.read (rankSide J 7) 0 (rankSide J 6), .read (rankSide J 7) 0 (rankBank J 9)]
def absorb12 : Routine (RankRegs J) 12 :=
  .seq (rankBank J 44) ((joinGroup12 J).bank 48)
    (.seq (rankBank J 44) ((absorbRead J).code (rankBank J 44)) (Barrier.freeReg (rankSide J 7)))

theorem absorb12_runs {a base cells f : Rows 12} {xs} (q : Queue12 J d U base (cells ∪ f) xs a)
    (u : RankStore J) (eq : u.heap = a ∪ (base ∪ (cells ∪ f))) (k : ℕ) (len : xs.length = 2^k)
    (zero : u.reg (rankSide J 1) = .nil) (head : u.reg (rankSide J 7) = queueHead xs)
    (dis : cells.Disjoint f) (keys : cells.keys = (queueIds xs).toFinset) :
    ∃ t, ∃ z : Operand, ∃ work, (absorb12 J).Runs u t work (groupPeak J xs base (cells ∪ f)) ∧
      work + z.phi ≤ queueBank xs + k * (passRate J * queueMass xs + 8) + 14 ∧
      t.heap = z.rows ∪ (base ∪ f) ∧ z.rows.Disjoint (base ∪ f) ∧
      z.stored J d ∧ z.hist ⊆ U ∧ z.live = queueLive xs ∧ z.weight = queueMass xs ∧
      z.live.image z.handle = queueHandles xs ∧ queueHandleAt [z] = queueHandleAt xs ∧ t.reg (rankSide J 6) = .ptr z.root ∧ t.reg (rankBank J 9) = .ptr z.root ∧
      ∀ i, i ≠ 9 → t.reg (rankBank J i) = u.reg (rankBank J i) := by
  obtain ⟨v, z, g, work, join, pay, heap, sep, bg, block, dom, live, wt, hands, links, changed, _, kept⟩ :=
    joinGroup12_runs q u.base eq k len zero head
  have run := Routine.bank_runs _ (u.extra (K := 48)) join
  rw [PointerMachine.Store.extend_base] at run
  let w := v.extend (u.extra (K := 48))
  obtain ⟨r, rd, root, _⟩ := links.1
  have m := Finmap.mem_of_lookup_eq_some rd
  have mem : z.addr ∈ base ∪ g := Finmap.mem_union.mpr (.inr m)
  have read : w.heap.lookup z.addr = some r := by
    change v.heap.lookup _ = _
    rw [heap, Finmap.lookup_union_right (fun h => sep _ h mem), Finmap.lookup_union_right (fun h => bg _ h m), rd]
  have addr : w.reg (rankSide J 7) = .ptr z.addr := by simpa [w, Store.extend, rankSide] using kept
  let x := (w.put (rankSide J 6) (.ptr z.root)).put (rankBank J 9) (.ptr z.root)
  have ev : (absorbRead J).exec w = some x := by
    simp [absorbRead, ops, Script.exec, Atom.exec, addr, read, root, x, Store.put, show rankSide J 7 ≠ rankSide J 6 by simp [rankSide]]
  have load := ((absorbRead J).sound (rankBank J 44) ev).1
  have free := Barrier.freeReg_runs x (rankSide J 7) (g := z.addr)
    (by simp [x, Store.put, addr, show rankSide J 7 ≠ rankSide J 6 by simp [rankSide]]) (Finmap.mem_of_lookup_eq_some read)
  have release := queueReleased changed links dis keys q.nd
  have sg : (z.rows ∪ base).Disjoint g :=
    rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp sep).2, bg⟩
  have sf : (z.rows ∪ base).Disjoint f :=
    fun i h hf => sg i h (Finmap.mem_erase.mp (release.symm ▸ hf)).2
  have step := Routine.seq_runs (rankBank J 44) run (Routine.seq_runs (rankBank J 44) load free)
  refine ⟨_, z, _, step.mono le_rfl ?_, ?_, ?_, rows_disjoint_union_right.mpr
    ⟨(rows_disjoint_union_right.mp sep).1, (rows_disjoint_union_left.mp sf).1⟩, block, dom, live, wt, hands, changed.binding, ?_, ?_, ?_⟩
  · have bound : w.size ≤ _ := run.output_size
    have size : x.size = w.size := rfl
    omega
  · simp only [absorbRead, ops, Script.cost]; omega
  · change v.heap.erase z.addr = _
    rw [heap, ← rows_union_assoc, rows_union_comm sg, rows_erase_union (fun h => sg _ h m),
      release, rows_union_comm (rows_disjoint_comm sf), rows_union_assoc]
  · change x.reg _ = _; simp [x, Store.put]
  · change x.reg _ = _; simp [x, Store.put]
  · intro i n
    change x.reg _ = _
    rw [show x.reg (rankBank J i) = w.reg (rankBank J i) by
      simp [x, Store.put, n]]
    simp [w, Store.extend, Store.extra, rankBank]
end Absorb


section Promotion
open Kinetic PrimaryChunkDLL Parametric Parametric.Outer.Catalog IntervalTree Sentinels.Symbolic PolyPage
variable {j : ℕ} {M : PhysMerger} {J : PhysJoinDelete M} {b : TicketBook}
  {tk : ℕ → ℕ} {tickets : Rows 12} {U : Finset Point}

private theorem swapHeap {a b : Rows 12} (h : a.Disjoint b) (f : Rows 12) :
    a ∪ (b ∪ f) = b ∪ (a ∪ f) := by rw [← rows_union_assoc, rows_union_comm h, rows_union_assoc]

theorem queueWithCalls {other f a c : Rows 12} {xs w order}
    (q : Queue12 J (ticketDir b tk) U (tickets ∪ other) f xs a)
    (sep : c.Disjoint (a ∪ ((tickets ∪ other) ∪ f))) (pool : CallPool12 tickets c w order) :
    Queue12 J (ticketDir b tk) U (c ∪ (tickets ∪ other)) f xs a := by
  obtain ⟨ca, cbf⟩ := rows_disjoint_union_right.mp sep
  obtain ⟨cb, cf⟩ := rows_disjoint_union_right.mp cbf
  refine ⟨q.blocks, q.apart, q.cells, q.nd, by rw [rows_union_assoc]; exact rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ca, q.sep⟩,
    rows_disjoint_union_left.mpr ⟨cf, q.bf⟩, ?_, ?_⟩
  · refine ⟨fun p m => ?_, q.dir.2⟩
    obtain ⟨r, rd, x, y⟩ := q.dir.1 p m
    have dis := Barrier.projectN_disjoint 2 cb
    rw [Barrier.projectN_union]
    exact ⟨r, by rw [Finmap.lookup_union_right (fun h => dis _ h (Finmap.mem_of_lookup_eq_some rd)), rd], x, y⟩
  · intro i r rd k l ptr
    rw [Finmap.keys_union]
    by_cases h : i ∈ c
    · rw [Finmap.lookup_union_left h] at rd
      apply Finset.mem_union_left
      rw [Finmap.keys_union]
      exact Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left (pool.closed10 i r rd k l ptr)
    · rw [Finmap.lookup_union_right h] at rd
      exact Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _) (q.closed i r rd k l ptr)

theorem RetireQueue.mass {f xs o} (q : RetireQueue (j := j) J b tk tickets.keys f xs o) :
    (goneIds b xs).length ≤ scanMass xs := by
  induction q with
  | nil => exact le_rfl
  | @cons x xs _ _ stored _ _ _ _ _ _ _ ih =>
    have bound := (ChainTree.chain_size x.live).trans ((Finset.card_le_card (J.live_sub_hist stored.1)).trans
      (J.hist_le_weight stored.1))
    change (x.chunks.flatten.map b.tag ++ goneIds b xs).length ≤ x.weight + scanMass xs
    rw [List.length_append, List.length_map, stored.2.2.1]
    exact Nat.add_le_add bound ih

theorem queueMass_eq (xs : List (Slot j)) : queueMass (xs.map Slot.operand) = scanMass xs := by
  simp [queueMass, scanMass, Function.comp_def, Slot.operand]

def rankRate (J : PhysJoinDelete M) := passRate J + 100 * insertUnit + J.C + 4000

theorem promotionCost (big : 256 ≤ j) {n l k bank phi : ℕ} (degree : Kinetic.degree j ≤ n)
    (cap : n ≤ 2^(j+1)) {S : Finset Point} (size : S.card ≤ n)
    (pay : k + phi ≤ bank + degreeLog j * (passRate J * n + 8) + 14) (scan : l ≤ 180 * n + 1) :
    l + 1 + (k + 1 + (buildCost (UpperChain S) (rankBudget j) + 4)) + blockPotential J j phi S ≤
      bank + rankRate J * (degreeLog j + 1) * n := by
  have log : 3 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have power := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  rw [Nat.succ_eq_add_one, show Nat.log 2 j + 1 = degreeLog j + 4 by unfold degreeLog; omega, pow_add] at power
  change j < Kinetic.degree j * 16 at power
  have chain := (ChainTree.chain_size S).trans size
  have price := buildCost_bound big (UpperChain S) (chain.trans cap)
  have both : (UpperChain S).length + ChainTree.hidden S ≤ n := by
    have := ChainTree.chain_size S; unfold ChainTree.hidden; omega
  have loss := Nat.mul_le_mul_left (exposureRate j) both
  have hidden := Nat.mul_le_mul_left J.C ((Nat.sub_le S.card (UpperChain S).length).trans size)
  have fixed := Nat.mul_le_mul_left (6 * insertUnit + 132) (show j+1 ≤ 16*n by omega)
  have lg : degreeLog j ≤ j := (Nat.sub_le ..).trans (Nat.log_le_self _ _)
  unfold rankRate blockPotential
  unfold ChainTree.hidden at *
  unfold exposureRate at loss price ⊢
  linarith only [loss, hidden, fixed, price, pay, scan, lg, big, power, degree,
    Nat.zero_le (insertUnit * degreeLog j * n), Nat.zero_le (J.C * degreeLog j * n),
    Nat.zero_le (passRate J * n), Nat.zero_le (degreeLog j * n), Nat.zero_le (insertUnit * n)]

variable (J)

def promote12 : Routine (RankRegs J) 12 :=
  .seq (rankBank J 44) (RegisterMap.program collectRank12 (rankBank J))
    (.seq (rankBank J 44) (absorb12 J) (RegisterMap.program birth12 (rankBank J)))

private theorem absorbedHeap {a c t other cells frame : Rows 12}
    (eq : a.Disjoint (c ∪ (t ∪ other ∪ frame)))
    (dis : c.Disjoint (t ∪ other ∪ (cells ∪ frame))) (sep : t.Disjoint (other ∪ frame)) :
    a ∪ (c ∪ (t ∪ other ∪ frame)) = c ∪ (t ∪ (a ∪ (other ∪ frame))) ∧
      c.Disjoint (t ∪ (a ∪ (other ∪ frame))) ∧ t.Disjoint (a ∪ (other ∪ frame)) := by
  simp only [rows_union_assoc] at eq dis ⊢
  simp only [rows_disjoint_union_right] at eq dis ⊢
  exact ⟨by rw [swapHeap eq.1, swapHeap eq.2.1],
    ⟨dis.1, rows_disjoint_comm eq.1, dis.2.1, dis.2.2.2⟩, rows_disjoint_comm eq.2.1,
    (rows_disjoint_union_right.mp sep).1, (rows_disjoint_union_right.mp sep).2⟩

/-- A full-rank promotion, including all old chunks and queue descriptors.
The queue includes a temporary cell for the incoming block. Its surviving
root is returned separately from the new chunk tree. -/
theorem promote12_runs (u : RankStore J) (xs : List (Slot j)) (base : ℕ)
    {a other cells frame old calls : Rows 12} {cs}
    (big : 256 ≤ j) (card : xs.length = degree j) (cap : scanMass xs ≤ 2^(j+1))
    (q : Queue12 J (ticketDir b tk) U (tickets ∪ other) (cells ∪ frame) (xs.map Slot.operand) a)
    (rq : RetireQueue J b tk tickets.keys (a ∪ ((tickets ∪ other) ∪ (cells ∪ frame))) xs old)
    (eq : u.heap = calls ∪ (old ∪ (a ∪ ((tickets ∪ other) ∪ (cells ∪ frame)))))
    (sep : calls.Disjoint (old ∪ (a ∪ ((tickets ∪ other) ∪ (cells ∪ frame)))))
    (ofr : old.Disjoint (a ∪ ((tickets ∪ other) ∪ (cells ∪ frame))))
    (tf : tickets.Disjoint (other ∪ frame)) (cf : cells.Disjoint frame)
    (keys : cells.keys = (queueIds (xs.map Slot.operand)).toFinset)
    (dom : ∀ p ∈ U, p ∈ b.domain)
    (cl : Closed6 tickets.keys tickets)
    (pts : ∀ q, issuedTag b q ∈ Finset.range b.next →
      PointAt12 tickets (tk (issuedTag b q)) (RecordKeys.Row.ofPoint (issuedTag b) q))
    (journal : Calls12 tk b tickets calls (journalOf J u) cs)
    (zero : u.reg (rankSide J 1) = .nil) (head : u.reg (rankSide J 7) = slotHead xs)
    (width : (journalOf J u).reg 3 = .scalar (rankBudget j))
    (nil : (journalOf J u).reg 4 = .nil)
    (gh : (journalOf J u).reg 6 = .nil) (gt : (journalOf J u).reg 7 = .nil)
    (cur : (journalOf J u).reg 20 = slotHead xs) :
    let ops := xs.map Slot.operand
    let live := queueLive ops
    let built := (Outer.Catalog.build base (rankBudget j) (UpperChain live)).ret
    ∃ t, ∃ z : Operand, ∃ o c work,
      (promote12 J).Runs u t work (u.size + (2*J.C+12)*scanMass xs + J.C + 8) ∧
      work + blockPotential J j z.phi z.live ≤ queueBank ops + rankRate J * (degreeLog j+1) * scanMass xs ∧
      t.heap = c ∪ (o ∪ (tickets ∪ (z.rows ∪ (other ∪ frame)))) ∧
      c.Disjoint (o ∪ (tickets ∪ (z.rows ∪ (other ∪ frame)))) ∧ o.Disjoint (tickets ∪ (z.rows ∪ (other ∪ frame))) ∧
      z.rows.Disjoint (tickets ∪ (other ∪ frame)) ∧
      z.stored J (ticketDir b tk) ∧ z.hist ⊆ U ∧ z.live = live ∧ z.weight = scanMass xs ∧
      z.live.image z.handle = queueHandles ops ∧ queueHandleAt [z] = queueHandleAt ops ∧ t.reg (rankSide J 6) = .ptr z.root ∧
      EditTree tk b tickets o (journalOf J t) (content built.tree) ∧
      Calls12 tk b tickets c (journalOf J t) (cs ++ [birthCall b (goneIds b xs) built]) ∧
      c.keys.card = calls.keys.card + (goneIds b xs).length + 3 * ((UpperChain live).length + (content built.tree).length) + 1 ∧
      (journalOf J t).reg 3 = .scalar (rankBudget j) ∧ (journalOf J t).reg 4 = .nil := by
  intro operands live built
  obtain ⟨v, c, collect, heap, dis, size, acc, h3, h4, _⟩ :=
    collectRank12_runs rq (journalOf J u) eq sep ofr (Retiring.start journal gh gt) pts cur nil
  rw [List.nil_append] at acc
  have call := RegisterMap.runs collectRank12 (rankBank J) u.reg collect
  unfold journalOf at call
  rw [RegisterMap.store_gather] at call
  let w := RegisterMap.store (rankBank J) u.reg v
  have same (i) : w.reg (rankSide J i) = u.reg (rankSide J i) :=
    RegisterMap.outside _ _ _ (fun k => rank_ne_side J k i)
  have inside (i) : w.reg (rankBank J i) = v.reg i := RegisterMap.inside ..
  obtain ⟨_, pool⟩ := acc.pool
  have q' := queueWithCalls q dis pool
  obtain ⟨ca, cf'⟩ := rows_disjoint_union_right.mp dis
  rw [swapHeap ca, ← rows_union_assoc c] at heap
  have len : operands.length = 2^degreeLog j := by rw [show operands = _ from rfl, List.length_map, card]; rfl
  obtain ⟨y, z, k, join, pay, out, zd, block, subset, line, weight, handles, binding, saved, root, keep⟩ :=
    absorb12_runs J q' w heap _ len ((same 1).trans zero) ((same 7).trans head) cf keys
  rw [rows_union_assoc c] at out zd
  obtain ⟨perm, cd, td⟩ := absorbedHeap zd cf' tf
  have eqv (i) (ne : i ≠ 9) : (journalOf J y).reg i = v.reg i := (keep i ne).trans (inside i)
  have ay : Retiring tk b tickets calls c (journalOf J y) cs (goneIds b xs) := by
    obtain ⟨⟨ids, pp⟩, ⟨addrs, cc⟩, sub, ⟨names, aa, no⟩, valid⟩ := acc
    refine ⟨⟨ids, ?_⟩, ⟨addrs, ?_⟩, sub, ⟨names, ?_, no⟩, valid⟩
    · rw [eqv 5 (by decide)]; exact pp
    · rw [eqv 45 (by decide), eqv 46 (by decide)]; exact cc
    · rw [eqv 6 (by decide), eqv 7 (by decide)]; exact aa
  have pos : 0 < rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨z', o, c', step, final, df, of', tree, calls', count, width', zero'⟩ :=
    birth12_runs (journalOf J y) base pos (out.trans perm) cd td ay.done.1 cl pts
      (fun p m => dom p (subset (J.live_sub_hist block m))) block root
      ((eqv 3 (by decide)).trans (h3.trans width)) ((eqv 4 (by decide)).trans h4) ay.done.2 ay.valid
  rw [line] at step tree calls' count
  have build := RegisterMap.runs birth12 (rankBank J) y.reg step
  unfold journalOf at build
  rw [RegisterMap.store_gather] at build
  let t := RegisterMap.store (rankBank J) y.reg z'
  have back : journalOf J t = z' := RegisterMap.gather_store ..
  have mass : queueMass operands = scanMass xs := queueMass_eq xs
  have wt : z.weight = scanMass xs := weight.trans mass
  have sz : live.card ≤ scanMass xs := by
    rw [show live = z.live from line.symm, ← wt]
    exact (Finset.card_le_card (J.live_sub_hist block)).trans (J.hist_le_weight block)
  have run := Routine.seq_runs (rankBank J 44) call (Routine.seq_runs (rankBank J 44) join build)
  have rowsDis := (rows_disjoint_union_right.mp zd).2
  rw [rows_union_assoc] at rowsDis
  refine ⟨t, z, o, c', _, run.mono le_rfl ?_, ?_, final, df, of', rowsDis, block, subset, line, wt,
    handles, binding, ?_, ?_⟩
  · have wsize : w.size ≤ u.size + (goneIds b xs).length := call.output_size
    have csize : (c ∪ (tickets ∪ other)).keys.card + (cells ∪ frame).keys.card ≤ w.size := by
      have wh : w.heap = a ∪ (c ∪ (tickets ∪ other) ∪ (cells ∪ frame)) := heap
      unfold Store.size; rw [wh, rows_union_card q'.sep, rows_union_card q'.bf]; omega
    have ysize := join.output_size
    have chain := (ChainTree.chain_size live).trans sz
    have num : (content built.tree).length ≤ scanMass xs := by
      rw [content, List.length_map]
      have flat : (ChainTree.sequence built.tree).flatMap Piece.points = UpperChain live :=
        (build_ok base _ live pos _ rfl).1.1
      have n := count_le_points (ChainTree.sequence built.tree)
      rw [flat] at n
      exact n.trans chain
    have oldMass := rq.mass
    have initial : (journalOf J u).size = u.size := rfl
    have ending : (journalOf J y).size = y.size := rfl
    change max ((journalOf J u).size + _) (max (groupPeak J operands _ _) ((journalOf J y).size +
      6 * (UpperChain live).length + 3 * (content built.tree).length + 5)) ≤ _
    rw [groupPeak, mass, Nat.add_mul (2*J.C)]
    rw [groupPeak, mass] at ysize
    omega
  · rw [line]
    rw [mass] at pay
    have bound := q.blocks.info.2.2.1
    rw [List.length_map, card, queueMass_eq] at bound
    exact promotionCost big bound cap sz pay le_rfl
  · change RegisterMap.words (rankBank J) y.reg z'.reg (rankSide J 6) = _
    rw [RegisterMap.outside _ _ _ (fun i => rank_ne_side J i 6)]
    exact saved
  · rw [back]
    exact ⟨tree, calls', by rw [count, size], width', zero'⟩
end Promotion


section Plan
open Kinetic

def readRank : Script 8 12 := ops [.read 0 1 5, .assignment (.arithmetic .add 5 2 5)]
def nextRank : Script 8 12 := ops [.read 0 2 0, .assignment (.arithmetic .add 4 2 4)]
def rankLoop12 : Routine 8 12 :=
  .repeatUntil (.less 5 1) 7 (.seq 7 (nextRank.code 7) (readRank.code 7))
def planRanks12 : Routine 8 12 := .seq 7 (readRank.code 7) rankLoop12

/-- Only the full prefix and the first non-full header are inspected. -/
inductive RankPrefix (m : Rows 12) (g : ℕ) : ℕ → List ℕ → ℕ → ℕ → Prop
  | finish {i r n} (read : m.lookup i = some r) (count : r 1 = .scalar (n : ℕ))
      (small : n+1 < g) : RankPrefix m g i [] i (n+1)
  | full {i r j ids stop size} (read : m.lookup i = some r)
      (count : r 1 = .scalar ((g-1 : ℕ) : ℝ)) (next : r 2 = .ptr j)
      (rec_ : RankPrefix m g j ids stop size) : RankPrefix m g i (i :: ids) stop size

private theorem readRank_runs (u : Desk) {i r} {n : ℕ}
    (read : u.heap.lookup i = some r) (count : r 1 = .scalar n)
    (arg : u.reg 0 = .ptr i) (one : u.reg 2 = .scalar 1) :
    (readRank.code 7).Runs u (u.put 5 (.scalar ((n+1 : ℕ) : ℝ))) 4 u.size := by
  refine (readRank.sound 7 ?_).1
  simp [readRank, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put, read, count, arg, one]

theorem planRanks12_runs {m g i ids stop size} (p : RankPrefix m g i ids stop size)
    (u : Desk) (eq : u.heap = m) (arg : u.reg 0 = .ptr i) (deg : u.reg 1 = .scalar g)
    (one : u.reg 2 = .scalar 1) {k : ℕ} (rank : u.reg 4 = .scalar k) :
    ∃ t, planRanks12.Runs u t (11 * ids.length + 6) u.size ∧ t.heap = m ∧
      t.reg 0 = .ptr stop ∧ t.reg 4 = .scalar ((k + ids.length : ℕ) : ℝ) ∧ t.reg 5 = .scalar size ∧
      ∀ j : Fin 8, j ≠ 0 → j ≠ 4 → j ≠ 5 → t.reg j = u.reg j := by
  have loop {i ids stop size} (q : RankPrefix m g i ids stop size) (x : Desk)
      (he : x.heap = m) (a : x.reg 0 = .ptr i) (d : x.reg 1 = .scalar g)
      (o : x.reg 2 = .scalar 1) {k : ℕ} (l : x.reg 4 = .scalar k)
      (test : ∀ r n, m.lookup i = some r → r 1 = .scalar (n : ℕ) → x.reg 5 = .scalar ((n+1 : ℕ) : ℝ)) :
      ∃ t, rankLoop12.Runs x t (11 * ids.length + 1) x.size ∧ t.heap = m ∧
        t.reg 0 = .ptr stop ∧ t.reg 4 = .scalar ((k+ids.length : ℕ) : ℝ) ∧ t.reg 5 = .scalar size ∧
        ∀ j : Fin 8, j ≠ 0 → j ≠ 4 → j ≠ 5 → t.reg j = x.reg j := by
    induction q generalizing x k with
    | finish read count small =>
      have done_ : (Comparison.less 5 1).target x = some true := by
        simp only [Comparison.target, d, test _ _ read count, Option.pure_def,
          Option.some.injEq, decide_eq_true_eq]
        exact_mod_cast small
      exact ⟨x, Routine.until_done done_, he, a, l, test _ _ read count, fun _ _ _ _ => rfl⟩
    | @full i r j ids stop size read count next tail ih =>
      have le : g ≤ (g-1)+1 := by omega
      have go : (Comparison.less 5 1).target x = some false := by
        simp only [Comparison.target, d, test _ _ read count, Option.pure_def,
          Option.some.injEq, decide_eq_false_iff_not, not_lt]
        exact_mod_cast le
      let y := (x.put 0 (.ptr j)).put 4 (.scalar ((k+1 : ℕ) : ℝ))
      have ev : nextRank.exec x = some y := by
        simp [nextRank, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put, y, a, he, read, next, l, o]
      have src : ∃ r n, m.lookup j = some r ∧ r 1 = .scalar (n : ℕ) := by
        cases tail with
        | finish rd n => exact ⟨_, _, rd, n⟩
        | full rd n => exact ⟨_, _, rd, n⟩
      obtain ⟨row, n, rd, cnt⟩ := src
      have step := readRank_runs y (he.symm ▸ rd : x.heap.lookup j = some row) cnt
        (by simp [y, Store.put]) (by simp [y, Store.put, o])
      let z := y.put 5 (.scalar ((n+1 : ℕ) : ℝ))
      obtain ⟨t, run, out, addr, level, num, keep⟩ := ih z he (by simp [z, y, Store.put])
        (by simp [z, y, Store.put, d]) (by simp [z, y, Store.put, o]) (k := k+1)
        (by simp [z, y, Store.put]) (by
          intro r' n' rd' cnt'
          obtain rfl := Option.some.inj (rd.symm.trans rd')
          have en : n = n' := by exact_mod_cast Word.scalar.inj (cnt.symm.trans cnt')
          simp [z, Store.put, en])
      have all := Routine.until_step go (Routine.seq_runs 7 (nextRank.sound 7 ev).1 step) run
      refine ⟨t, all.mono ?_ ?_, out, addr, ?_, num, ?_⟩
      · simp only [nextRank, ops, Script.cost, List.length_cons]; omega
      · have s : y.size = x.size := rfl
        have s' : z.size = x.size := rfl
        change max (max x.size (max x.size y.size)) (max z.size z.size) ≤ _
        omega
      · rw [level, List.length_cons, show k+1+ids.length = k+(ids.length+1) by omega]
      · intro q n0 n4 n5; rw [keep q n0 n4 n5]; simp [z, y, Store.put, n0, n4, n5]
  have src : ∃ r n, m.lookup i = some r ∧ r 1 = .scalar (n : ℕ) := by
    cases p with
    | finish rd n => exact ⟨_, _, rd, n⟩
    | full rd n => exact ⟨_, _, rd, n⟩
  obtain ⟨r, n, rd, cnt⟩ := src
  let x := u.put 5 (.scalar ((n+1 : ℕ) : ℝ))
  have start := readRank_runs u (eq.symm ▸ rd) cnt arg one
  obtain ⟨t, run, out, addr, level, num, keep⟩ := loop p x eq (by simp [x, Store.put, arg])
    (by simp [x, Store.put, deg]) (by simp [x, Store.put, one]) (k := k) (by simp [x, Store.put, rank])
    (by
      intro r' n' rd' cnt'
      obtain rfl := Option.some.inj (rd.symm.trans rd')
      have en : n = n' := by exact_mod_cast Word.scalar.inj (cnt.symm.trans cnt')
      simp [x, Store.put, en])
  refine ⟨t, (Routine.seq_runs 7 start run).mono (by omega) (max_self _).le, out, addr, level, num, ?_⟩
  intro q n0 n4 n5; rw [keep q n0 n4 n5]; simp [x, Store.put, n5]
end Plan

end DCH.Unified.Bootstrap.PrimaryCatalog
