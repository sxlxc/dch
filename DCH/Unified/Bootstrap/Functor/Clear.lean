module

public import DCH.Unified.Bootstrap.Functor.ClearData
import Mathlib.Tactic

/-! Reclaim a complete epoch without increasing the peak. The first cabinet
row already pays for the scratch row used by the primary guard. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

variable {r a n : ℕ} {owned frame cab : Rows 12} {row : Fin 12 → Word} {xs : List ℕ}

theorem insert_right {b f : Rows 12} (d : b.Disjoint f) (miss : a ∉ b) (v : Fin 12 → Word) :
    (b ∪ f).insert a v = b ∪ f.insert a v := by
  rw [rows_union_comm d, PolyNavAlloc.insert_union_left,
    rows_union_comm (rows_disjoint_insert_left (rows_disjoint_comm d) miss)]

def clearLoaded (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (RegisterMap.program (sweepBank 2) (low J S))
    (.seq (guard J S) (clearData J S)
      (RegisterMap.program ((resetHeader 2).code (rTmp 2)) (low J S)))

theorem clearLoaded_runs (pack : Packed J cp u x amount cab (row 1) xs)
    (s : Mem J S) (heap : s.heap = cab ∪ (x.data ∪ frame).insert a row)
    (sep : cab.Disjoint ((x.data ∪ frame).insert a row)) (dis : x.data.Disjoint frame)
    (miss : a ∉ x.data) (fresh : a ∉ frame) (link : Attached frame r a)
    (ptr : s.reg (header J S) = .ptr a) (spare : Spare row)
    (args : ∀ k, s.reg (saved J S k) = x.bank k) :
    ∃ t b work, (clearLoaded J S).Runs s t work s.size ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ EmptyAt t.heap r a b ∧
      (∀ w, b.lookup a = some w →
        w 3 = row 3 ∧ w 5 = row 5 ∧ w 10 = row 10 ∧ w 11 = row 11) ∧
      work ≤ (S.clearC + 30) * (x.owned.keys.card + 1) +
        sweepRate J * (1 + x.prim.keys.card) + (4 * x.tickets.keys.card + 20) +
        (4 * cab.keys.card + 23) + 3 := by
  obtain ⟨p, first, out, addr, size, regs⟩ :=
    sweepBank_runs (RegisterMap.gather (low J S) s) (by decide : 0 < 2)
      heap sep ptr pack.chain pack.footprint.symm pack.distinct
  obtain ⟨v, one, hv, inside, _⟩ :=
    PolyNavAlloc.regMap_emb_runs _ (low J S) s first
  have arg (k) : v.reg (saved J S k) = x.bank k :=
    (inside (rBank 2 k)).trans ((regs k).trans (args k))
  have start := hv.trans out
  rw [insert_right dis miss] at start
  obtain ⟨w, k, two, hw, held, time⟩ := clearData_runs pack.toValid v start
    (rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm dis) miss)) arg
  have pw := held.trans ((inside (rHdr 2)).trans addr)
  obtain ⟨q, b, last, hq, df, empty, keep⟩ :=
    reset_runs (RegisterMap.gather (low J S) w) hw fresh link pw (by simpa [Spare] using spare)
  obtain ⟨t, three, ht, _, _⟩ := PolyNavAlloc.regMap_emb_runs _ (low J S) w last
  have run := Routine.seq_runs (guard J S) one (Routine.seq_runs (guard J S) two three)
  refine ⟨t, b, _, run.mono le_rfl ?_, ht.trans hq, df, ht.symm ▸ empty, ?_, by omega⟩
  · have sz : v.size + 1 ≤ s.size := by unfold Store.size; rw [hv]; exact size
    exact max_le le_rfl (max_le sz (two.output_size.trans sz))
  · intro b hb
    simpa using keep b hb

def loadBank (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  RegisterMap.program ((unspill 2).code (rTmp 2)) (low J S)

def lazyTest (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Comparison (Regs J S) :=
  .equal (saved J S 4) (saved J S 10)

def epochClear12 (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (loadBank J S)
    (.branch (lazyTest J S) (.skip _ _) (clearLoaded J S))

def clearCost (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  FunctorEpoch.clearRate S (sweepRate J) ((unspill 2).cost + 5)

def Preserved (a : ℕ) (old newRows : Rows 12) :=
  ∀ v w, old.lookup a = some v → newRows.lookup a = some w →
    w 3 = v 3 ∧ w 5 = v 5 ∧ w 10 = v 10 ∧ w 11 = v 11

theorem epochClear12_runs (s : Mem J S) (heap : s.heap = owned ∪ frame)
    (dis : owned.Disjoint frame) (ok : Active J S cp u n amount s.heap r a owned)
    (ptr : s.reg (low J S (rNode 2)) = .ptr r) :
    ∃ t b work, (epochClear12 J S).Runs s t work s.size ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ EmptyAt t.heap r a b ∧
      Preserved a owned b ∧ work ≤ clearCost J S * (1 + owned.keys.card) := by
  obtain ⟨⟨rr, rd, one, two⟩, _, w, miss, split, out, _, spare, y, c, ids, pack, rfl, _, _⟩ := ok
  have hr : frame.lookup r = some rr := by
    rwa [heap, Finmap.lookup_union_right (mt Finmap.mem_keys.mpr out)] at rd
  have rwA : owned.lookup a = some w := by rw [split, Finmap.lookup_insert]
  have mem := Finmap.mem_of_lookup_eq_some rwA
  have ha : s.heap.lookup a = some w := by rw [heap, Finmap.lookup_union_left mem, rwA]
  have fresh := dis a mem
  have sub : c.Disjoint frame ∧ y.data.Disjoint frame := by
    apply rows_disjoint_union_left.mp
    exact fun i m => dis i (by rw [split]; exact Finmap.mem_insert.mpr (.inr m))
  have nc : a ∉ c := fun m => miss (Finmap.mem_union.mpr (.inl m))
  have ny : a ∉ y.data := fun m => miss (Finmap.mem_union.mpr (.inr m))
  have outer := rows_disjoint_union_right.mpr ⟨pack.dis, sub.1⟩
  have hc : ChainAt s.heap (w 1) ids y.bank := by
    refine pack.chain.mono ?_
    intro i hi
    have m := Finmap.mem_keys.mp (pack.chain.live i hi)
    have io : i ∈ owned := by
      rw [split]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl m)))
    rw [heap, Finmap.lookup_union_left io, split, Finmap.lookup_insert_of_ne _
      (show i ≠ a from fun eq => nc (eq ▸ m)), Finmap.lookup_union_left m]
  obtain ⟨z, load, hz, _, _, _, hdr, bank⟩ :=
    unspill_runs_chain 2 (RegisterMap.gather (low J S) s) (by decide) ptr rd one ha hc
  obtain ⟨v, run, hv, regs, _⟩ := PolyNavAlloc.regMap_emb_runs _ (low J S) s load
  have same : v.heap = s.heap := hv.trans hz
  have args (k) : v.reg (saved J S k) = y.bank k := (regs _).trans (bank k)
  have test : (lazyTest J S).target v = some false := by
    simp [lazyTest, Comparison.target, args, Image.bank, Image.head]
  have start : v.heap = c ∪ (y.data ∪ frame).insert a w := by
    rw [same, heap, split, ← rows_insert_union fresh, rows_union_assoc, insert_right outer nc]
  obtain ⟨t, b, k, clear, ht, df, empty, keep, time⟩ :=
    clearLoaded_runs pack v start (rows_disjoint_comm (rows_disjoint_insert_left
      (rows_disjoint_comm outer) nc)) sub.2 ny fresh ⟨rr, hr, one, two⟩ ((regs _).trans hdr) spare args
  have tail := Routine.branch_runs (P := Routine.skip _ _) (Q := clearLoaded J S) test clear
  refine ⟨t, b, _, (Routine.seq_runs (guard J S) run tail).mono le_rfl ?_,
    ht, df, empty, ?_, ?_⟩
  · have size : v.size = s.size := congrArg (fun f : Rows 12 => f.keys.card) same
    exact max_le le_rfl (max_le size.le size.le)
  · intro old newRow read
    obtain rfl := Option.some.inj (read.symm.trans rwA)
    exact keep newRow
  · have inc : (c ∪ y.data).keys ⊆ owned.keys := by
      rw [split, PolyNavAlloc.rows_keys_insert]; exact Finset.subset_insert ..
    rw [Image.data, Finmap.keys_union, Finmap.keys_union] at inc
    exact FunctorEpoch.clear_runs S
      (nav := y.owned) (tickets := y.tickets) (prim := y.prim) (cab := c)
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans inc))
      (by rw [Image.owned, Finmap.keys_union]; exact Finset.subset_union_left)
      (Finset.subset_union_right.trans (Finset.subset_union_right.trans inc))
      (Finset.subset_union_left.trans inc) (by omega) le_rfl le_rfl le_rfl le_rfl le_rfl

end DCH.Unified.Bootstrap.Functor
