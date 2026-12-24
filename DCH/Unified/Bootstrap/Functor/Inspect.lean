module

public import DCH.Unified.Bootstrap.Functor.Detached
import Mathlib.Tactic

/-! Read the bridge and cabinet without touching the heap. The growth
test compares the actual insertion history with the saved power of two. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open Merger.Physical.BridgeCode (Atom)
variable {owned : Rows 12} {r a n : ℕ}

structure Loaded (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp : ℕ)
    (u : Phase M hp j) (n amount : ℕ) (s : Mem J S) (r a : ℕ) (owned : Rows 12) : Prop where
  valid : Active J S cp u n amount s.heap r a owned
  node : s.reg (low J S (rNode 2)) = .ptr r
  hdr : s.reg (header J S) = .ptr a
  values : ∃ x : Image S j, ∃ cab ids, ∃ row : Fin 12 → Word,
    Packed J cp u x amount cab (row 1) ids ∧ owned = (cab ∪ x.data).insert a row ∧
    a ∉ cab ∪ x.data ∧ row 4 = .scalar n ∧ ∀ k, s.reg (saved J S k) = x.bank k

theorem readBank_runs (s : Mem J S) {frame : Rows 12} (heap : s.heap = owned ∪ frame)
    (ok : Active J S cp u n amount s.heap r a owned) (ptr : s.reg (low J S (rNode 2)) = .ptr r) :
    ∃ t, (loadBank J S).Runs s t (unspill 2).cost s.size ∧ t.heap = s.heap ∧
      Loaded J S cp u n amount t r a owned ∧
      t.reg (low J S (rX 2)) = s.reg (low J S (rX 2)) ∧
      t.reg (low J S (rY 2)) = s.reg (low J S (rY 2)) := by
  have start := ok
  obtain ⟨⟨rr, rd, one, _⟩, _, w, miss, split, _, hist, _, y, c, ids, pack, rfl, _, _⟩ := start
  have ha : s.heap.lookup a = some w := by
    rw [heap, Finmap.lookup_union_left (Finmap.mem_keys.mp ok.mem), split, Finmap.lookup_insert]
  have hc : ChainAt s.heap (w 1) ids y.bank := by
    refine pack.chain.mono ?_
    intro i hi
    have m := Finmap.mem_keys.mp (pack.chain.live i hi)
    have io : i ∈ owned := by
      rw [split]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl m)))
    have ne : i ≠ a := fun e => miss (Finmap.mem_union.mpr (.inl (e ▸ m)))
    rw [heap, Finmap.lookup_union_left io, split, Finmap.lookup_insert_of_ne _ ne,
      Finmap.lookup_union_left m]
  obtain ⟨v, run, hv, node, left, right, addr, bank⟩ :=
    unspill_runs_chain 2 (RegisterMap.gather (low J S) s) (by decide) ptr rd one ha hc
  obtain ⟨t, load, ht, regs, _⟩ := PolyNavAlloc.regMap_emb_runs _ (low J S) s run
  have same : t.heap = s.heap := ht.trans hv
  exact ⟨t, load, same, ⟨same.symm ▸ ok, (regs _).trans node, (regs _).trans addr,
    y, c, ids, w, pack, split, miss, hist, fun k => (regs _).trans (bank k)⟩,
    (regs _).trans left, (regs _).trans right⟩

def historyRead (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Atom (Regs J S) 12 :=
  .read (header J S) 4 (guard J S)

def edgeTest (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Comparison (Regs J S) :=
  .equal (guard J S) (saved J S 12)

def inspectEpoch (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (loadBank J S) (historyRead J S).code

theorem inspectEpoch_runs (s : Mem J S) {frame : Rows 12} (heap : s.heap = owned ∪ frame)
    (ok : Active J S cp u n amount s.heap r a owned) (ptr : s.reg (low J S (rNode 2)) = .ptr r) :
    ∃ t, (inspectEpoch J S).Runs s t ((unspill 2).cost + 2) s.size ∧ t.heap = s.heap ∧
      Loaded J S cp u n amount t r a owned ∧
      (edgeTest J S).target t = some (decide (n = 2^(j+1))) := by
  obtain ⟨v, run, hv, loaded, _⟩ := readBank_runs s heap ok ptr
  obtain ⟨y, cab, ids, row, pack, split, miss, hist, bank⟩ := loaded.values
  have rd : v.heap.lookup a = some row := by
    rw [hv, heap, Finmap.lookup_union_left (Finmap.mem_keys.mp ok.mem), split, Finmap.lookup_insert]
  let t := v.put (guard J S) (.scalar n)
  have ev : (historyRead J S).exec v = some t := by
    simp [historyRead, Atom.exec, loaded.hdr, rd, hist, t]
  have same : v.size = s.size := congrArg (fun f : Rows 12 => f.keys.card) hv
  have args (k) : t.reg (saved J S k) = y.bank k := by
    have ne : saved J S k ≠ guard J S := by
      intro e; have := congrArg Fin.val ((low J S).injective e); simp [rBank, rTmp] at this; omega
    exact (Function.update_of_ne ne ..).trans (bank k)
  refine ⟨t, (Routine.seq_runs (guard J S) run (Atom.sound ev).1).mono le_rfl
    (max_le le_rfl same.le), hv, ⟨loaded.valid, ?_, ?_, y, cab, ids, row, pack, split, miss, hist, args⟩, ?_⟩
  · exact (Function.update_of_ne (show low J S (rNode 2) ≠ guard J S from
      fun e => (by decide : rNode 2 ≠ rTmp 2) ((low J S).injective e)) (.scalar n) v.reg).trans loaded.node
  · exact (Function.update_of_ne (show header J S ≠ guard J S from
      fun e => (by decide : rHdr 2 ≠ rTmp 2) ((low J S).injective e)) (.scalar n) v.reg).trans loaded.hdr
  · have value : t.reg (guard J S) = .scalar n := by simp [t, Store.put]
    simp only [edgeTest, Comparison.target, value, args]
    change some (decide (Word.scalar n = Word.scalar ((2^(j+1) : ℕ) : ℝ))) = _
    simp only [Word.scalar.injEq, Nat.cast_inj]

end DCH.Unified.Bootstrap.Functor
