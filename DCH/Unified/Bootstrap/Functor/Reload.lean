module

public import DCH.Unified.Bootstrap.Functor.Init
import Mathlib.Tactic

/-! Traversal of a detached scan list. The extra registers keep both the
moving cursor and the original head, so the whole list can be released
after the last iteration. The return value is the dependent kernel fold. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open Merger.Physical.BridgeCode

namespace Reload
variable {R : ℕ} {T : Type} {D' : ℕ → ℕ}
abbrev cursor (R : ℕ) (i : Fin 8) := Fin.natAdd R i
abbrev input (width : 3 ≤ R) (i : Fin 3) := Fin.castAdd 8 (Fin.castLE width i)

def fetch (width : 3 ≤ R) : Script (R + 8) 12 :=
  ops [.assignment (.copy (cursor R 3) (input width 0)),
    .read (cursor R 0) 0 (input width 1), .read (cursor R 0) 1 (input width 2),
    .read (cursor R 0) 2 (cursor R 0)]

def loop (width : 3 ≤ R) (P : Routine R 12) : Routine (R + 8) 12 :=
  .repeatUntil (.equal (cursor R 0) (cursor R 2)) (cursor R 7)
    (.seq (cursor R 7) ((fetch width).code (cursor R 7)) (P.bank 8))

def release (R : ℕ) : Routine (R + 8) 12 :=
  RegisterMap.program freeScanList12 (Fin.natAddEmb R)

def reload (width : 3 ≤ R) (P : Routine R 12) : Routine (R + 8) 12 :=
  .seq (cursor R 7) (loop width P) (release R)

@[simp] private theorem curEq (i k : Fin 8) : cursor R i = cursor R k ↔ i = k := by
  simp [cursor, Fin.ext_iff]

@[simp] private theorem curNe (i : Fin 8) (w : 3 ≤ R) (k) : cursor R i ≠ input w k := by
  intro e; have := congrArg Fin.val e; simp [cursor, input] at this; omega

@[simp] private theorem inEq (w : 3 ≤ R) (i k) : input w i = input w k ↔ i = k := by
  simp [input, Fin.ext_iff]

variable {w : 3 ≤ R} {P : Routine R 12} {K : ℕ → Type} {A : EpochUpdates K D'}
  {big : 256 ≤ j} {r : ℕ} {scan : Rows 12} {peak price : ℕ}
  {rep : K j → ℕ → Rows 12 → Prop}

def Step (w : 3 ≤ R) (P : Routine R 12) (A : EpochUpdates K D')
    (big : 256 ≤ j) (r peak price : ℕ) (rep : K j → ℕ → Rows 12 → Prop) :=
  ∀ (q : K j) (p : Point) (fresh : p ∉ A.lines q) (room : A.count q + 1 ≤ 2^(j+1))
    (s : Store R 12) (credit : ℕ), rep q credit s.heap →
    s.reg (Fin.castLE w 0) = .ptr r → s.reg (Fin.castLE w 1) = .scalar p.1 →
    s.reg (Fin.castLE w 2) = .scalar p.2 →
    ∃ t balance work, P.Runs s t work peak ∧ rep (A.add q p big room fresh).ret balance t.heap ∧
      work + balance ≤ credit + price

theorem loop_runs (step : Step w P A big r peak price rep)
    (framed : ∀ q n heap, rep q n heap → Subheap scan heap ∧ heap.keys.card ≤ peak)
    (xs : List Point) (q : K j) (unique : xs.Nodup) (fresh : ∀ p ∈ xs, p ∉ A.lines q)
    (fit : A.count q + xs.length ≤ 2^(j+1))
    (s : Store (R + 8) 12) {credit : ℕ} (ok : rep q credit s.heap)
    (addr : s.reg (cursor R 3) = .ptr r) (nil : s.reg (cursor R 2) = .nil)
    {ids : List ℕ} (chain : PairChain scan (s.reg (cursor R 0)) (xs.map pairPoint) ids) :
    let out := ((A.loader j big).run xs q unique fresh (fun _ _ => trivial) fit).1.ret
    ∃ t balance work, (loop w P).Runs s t (work + 1) peak ∧ rep out balance t.heap ∧
      t.reg (cursor R 1) = s.reg (cursor R 1) ∧ t.reg (cursor R 2) = .nil ∧
      t.reg (cursor R 5) = s.reg (cursor R 5) ∧ t.reg (cursor R 6) = s.reg (cursor R 6) ∧
      FunctorEpoch.Reload (price + 11) xs credit balance work := by
  induction xs generalizing q s credit ids with
  | nil =>
    have empty := chain.spine
    have len : ids.length = 0 := empty.2.2
    have done_ : (Comparison.equal (cursor R 0) (cursor R 2)).target s = some true := by
      simp [Comparison.target, nil, empty.1, List.eq_nil_of_length_eq_zero len, Arena.front]
    exact ⟨s, credit, 0, (Routine.until_done done_).mono le_rfl (framed _ _ _ ok).2,
      ok, rfl, nil, rfl, rfl, .nil credit⟩
  | cons p ps ih =>
    generalize cur : s.reg (cursor R 0) = c at chain
    rw [List.map_cons] at chain
    cases chain with
    | @cons i _ next _ _ rd tail =>
      have go : (Comparison.equal (cursor R 0) (cursor R 2)).target s = some false := by
        simp [Comparison.target, nil, cur]
      let y := (((s.put (input w 0) (.ptr r)).put (input w 1) (.scalar p.1)).put
        (input w 2) (.scalar p.2)).put (cursor R 0) next
      have ev : (fetch w).exec s = some y := by
        simp [fetch, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, y, addr, cur,
          (framed _ _ _ ok).1 _ _ rd, pairRow, pairPoint]
      have room : A.count q + 1 ≤ 2^(j+1) := by rw [List.length_cons] at fit; omega
      have new := fresh p List.mem_cons_self
      let z := A.add q p big room new
      have add := A.add_ok q p big room new
      have port0 : y.reg (input w 0) = .ptr r := by
        simp [y, Store.put, Ne.symm (curNe 0 w 0)]
      have port1 : y.reg (input w 1) = .scalar p.1 := by
        simp [y, Store.put, Ne.symm (curNe 0 w 1)]
      have port2 : y.reg (input w 2) = .scalar p.2 := by
        simp [y, Store.put, Ne.symm (curNe 0 w 2)]
      obtain ⟨t, n, work, run, post, paid⟩ :=
        step q p new room (y.base (K := 8)) credit ok port0 port1 port2
      have bank := Routine.bank_runs P (y.extra (K := 8)) run
      rw [PointerMachine.Store.extend_base] at bank
      let v := t.extend (y.extra (K := 8))
      have saved (k : Fin 8) : v.reg (cursor R k) = y.reg (cursor R k) := by
        simp [v, cursor, Store.extend, Store.extra]
      have live : A.lines z.ret = insert p (A.lines q) := add.2.1
      have more : ∀ x ∈ ps, x ∉ A.lines z.ret := by
        intro x hx
        rw [live, Finset.mem_insert]
        exact fun h => h.elim (fun eq => (List.nodup_cons.mp unique).1 (eq ▸ hx))
          (fresh x (.tail _ hx))
      have cap : A.count z.ret + ps.length ≤ 2^(j+1) := by
        rw [show A.count z.ret = A.count q + 1 from add.1]
        rw [List.length_cons] at fit
        omega
      have head : v.reg (cursor R 0) = next := by simp [saved, y, Store.put]
      obtain ⟨last, balance, cost, rest, rep', kept, empty, five, six, budget⟩ :=
        ih z.ret (List.nodup_cons.mp unique).2 more cap v post
          (by simp [saved, y, Store.put, addr]) (by simp [saved, y, Store.put, nil])
          (head.symm ▸ tail)
      have one := Routine.seq_runs (cursor R 7) ((fetch w).sound (cursor R 7) ev).1 bank
      have all := Routine.until_step go one rest
      refine ⟨last, balance, work + 11 + cost, all.mono ?_ ?_, rep',
        kept.trans (by simp [saved, y, Store.put]), empty, five.trans (by simp [saved, y, Store.put]),
        six.trans (by simp [saved, y, Store.put]), .cons p (by omega) budget⟩
      · simp only [fetch, ops, Script.cost]; omega
      · have start : s.size ≤ peak := (framed _ _ _ ok).2
        have mid : v.size ≤ peak := bank.output_size
        exact max_le (max_le start (max_le start le_rfl)) (max_le mid le_rfl)

/-- The scan is disjoint from the new resident at every iteration. -/
def Framed (rep post : K j → ℕ → Rows 12 → Prop) (scan : Rows 12) (peak : ℕ) :=
  ∀ q n h, rep q n h → h.keys.card ≤ peak ∧
    ∃ rest, h = scan ∪ rest ∧ scan.Disjoint rest ∧ post q n rest

theorem reload_runs {post : K j → ℕ → Rows 12 → Prop}
    (step : Step w P A big r peak price rep) (frame : Framed rep post scan peak)
    (xs : List Point) (q : K j) (unique : xs.Nodup) (fresh : ∀ p ∈ xs, p ∉ A.lines q)
    (fit : A.count q + xs.length ≤ 2^(j+1))
    (s : Store (R + 8) 12) {credit : ℕ} (ok : rep q credit s.heap)
    (addr : s.reg (cursor R 3) = .ptr r) (nil : s.reg (cursor R 2) = .nil)
    (head : s.reg (cursor R 0) = s.reg (cursor R 1))
    (list : ScanList12 scan (s.reg (cursor R 1)) xs) :
    let out := ((A.loader j big).run xs q unique fresh (fun _ _ => trivial) fit).1.ret
    ∃ t balance work, (reload w P).Runs s t (work + 4 * xs.length + 3) peak ∧
      post out balance t.heap ∧
      t.reg (cursor R 5) = s.reg (cursor R 5) ∧ t.reg (cursor R 6) = s.reg (cursor R 6) ∧
      FunctorEpoch.Reload (price + 11) xs credit balance work := by
  obtain ⟨ids, keys, nd, chain⟩ := list.chain
  have pre : ∀ q n h, rep q n h → Subheap scan h ∧ h.keys.card ≤ peak := by
    intro q n h H
    obtain ⟨size, rest, eq, _, _⟩ := frame q n h H
    refine ⟨?_, size⟩
    intro i row rd
    rw [eq, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  obtain ⟨v, n, cost, run, result, kept, zero, five, six, paid⟩ :=
    loop_runs step pre xs q unique fresh fit s ok addr nil (head.symm ▸ chain)
  obtain ⟨size, rest, eq, dis, done_⟩ := frame _ _ _ result
  have list' : ScanList12 scan (v.reg (cursor R 1)) xs := by
    rw [kept]; exact ⟨ids, keys, nd, chain⟩
  obtain ⟨z, sweep, out, _, preserve⟩ :=
    freeScanList12_runs (RegisterMap.gather (Fin.natAddEmb R) v) eq dis list' zero
  obtain ⟨t, free, ht, inside, _⟩ :=
    PolyNavAlloc.regMap_emb_runs _ (Fin.natAddEmb R) v sweep
  exact ⟨t, n, cost, (Routine.seq_runs (cursor R 7) run free).mono (by omega)
    (max_le le_rfl size), by rw [ht, out]; exact done_,
    (inside 5).trans ((preserve 5 (by decide) (by decide)).trans five),
    (inside 6).trans ((preserve 6 (by decide) (by decide)).trans six), paid⟩

theorem boundary_runs (old : K j) (large : 256 ≤ j) (n : ℕ)
    (fits : A.count old ≤ n) (edge : n = 2^(j+1))
    {rep post : K (j + 1) → ℕ → Rows 12 → Prop}
    (step : Step w P A (large.trans (Nat.le_succ _)) r peak price rep)
    (frame : Framed rep post scan peak)
    (s : Store (R + 8) 12) {credit : ℕ} (ok : rep (A.init (j+1)).ret credit s.heap)
    (addr : s.reg (cursor R 3) = .ptr r) (nil : s.reg (cursor R 2) = .nil)
    (head : s.reg (cursor R 0) = s.reg (cursor R 1))
    (list : ScanList12 scan (s.reg (cursor R 1)) (A.scan old).ret) :
    let out := (A.rebuild old large n fits edge).ret
    ∃ t balance work, (reload w P).Runs s t (work + 4 * (A.scan old).ret.length + 3) peak ∧
      post out balance t.heap ∧
      t.reg (cursor R 5) = s.reg (cursor R 5) ∧ t.reg (cursor R 6) = s.reg (cursor R 6) ∧
      FunctorEpoch.Reload (price + 11) (A.scan old).ret credit balance work := by
  have start := A.init_ok (j+1) (large.trans (Nat.le_succ _))
  have xs := A.scan_ok old large
  exact reload_runs step frame _ _ xs.1 (fun p _ => by rw [start.2.1]; exact Finset.notMem_empty p)
    (by rw [start.1, Nat.zero_add]
        exact xs.2.2.1.trans (fits.trans (edge ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
    s ok addr nil head list

end Reload
end DCH.Unified.Bootstrap.Functor
