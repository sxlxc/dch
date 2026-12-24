module

public import DCH.Unified.Bootstrap.Functor.SaveBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {n r a : ℕ} {row : Fin 12 → Word} {cab frame owned : Rows 12}
    {ids : List ℕ} {bank : Fin 16 → Word}

theorem open_data (pack : Packed J cp u x amount cab (row 1) ids)
    {s : Mem J S} (heap : s.heap = owned ∪ frame) (dis : owned.Disjoint frame)
    (eq : owned = (cab ∪ x.data).insert a row) (miss : a ∉ cab ∪ x.data) :
    s.heap = x.data ∪ (cab ∪ frame.insert a row) ∧ x.data.Disjoint (cab ∪ frame.insert a row) ∧
      cab.Disjoint (frame.insert a row) ∧ a ∉ frame ∧
      (cab ∪ frame.insert a row).keys.card = frame.keys.card + 3 := by
  rw [eq] at heap dis
  have absent := dis a (Finmap.mem_insert.mpr (.inl rfl))
  have af : (cab ∪ x.data).Disjoint frame :=
    fun i h k => dis i (Finmap.mem_insert.mpr (.inr h)) k
  have d : (cab ∪ x.data).Disjoint (frame.insert a row) :=
    rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm af) miss)
  obtain ⟨cf, df⟩ := rows_disjoint_union_left.mp d
  refine ⟨?_, rows_disjoint_union_right.mpr ⟨rows_disjoint_comm pack.dis, df⟩, cf, absent, ?_⟩
  · rw [heap, ← rows_insert_union absent, insert_right af miss, rows_union_comm pack.dis, rows_union_assoc]
  · rw [rows_union_card cf, pack.footprint, List.toFinset_card_of_nodup pack.distinct, pack.chain.length,
      PolyNavAlloc.rows_keys_insert, Finset.card_insert_of_notMem (mt Finmap.mem_keys.mp absent)]
    omega

theorem save_active (inc : ℕ) (s : Mem J S) (valid : Valid J cp u x amount)
    (heap : s.heap = x.data ∪ (cab ∪ frame.insert a row))
    (dis : x.data.Disjoint (cab ∪ frame.insert a row)) (cf : cab.Disjoint (frame.insert a row))
    (addr : s.reg (header J S) = .ptr a) (ptr : s.reg (low J S (rNode 2)) = .ptr r)
    (args : ∀ k, s.reg (saved J S k) = x.bank k)
    (chain : ChainAt (B := 2) cab (row 1) ids bank)
    (keys : cab.keys = ids.toFinset) (nd : ids.Nodup)
    (hist : row 4 = .scalar n) (spare : Spare row)
    (fresh : a ∉ frame) (link : Attached frame r a) (old : owned.lookup a = some row) :
    ∃ t b, (saveBank J S inc).Runs s t 82 (s.size + 2) ∧ t.heap = b ∪ frame ∧
      b.Disjoint frame ∧ Active J S cp u (n+inc) amount t.heap r a b ∧
      Preserved a owned b ∧ t.reg (low J S (rNode 2)) = .ptr r := by
  obtain ⟨dc, df⟩ := rows_disjoint_union_right.mp dis
  have da : a ∉ x.data := fun h => df a h (Finmap.mem_insert.mpr (.inl rfl))
  have d : x.data.Disjoint frame := fun i h k => df _ h (Finmap.mem_insert.mpr (.inr k))
  rw [← rows_union_assoc, rows_union_comm dc, rows_union_assoc, ← insert_right d da] at heap
  have sep : cab.Disjoint ((x.data ∪ frame).insert a row) := by
    rw [insert_right d da]; exact rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dc, cf⟩
  obtain ⟨t, c, run, out, ct, ks, next, node⟩ :=
    saveBank_runs inc s heap sep addr hist chain keys nd args
  let w := rootsRow x row (n+inc)
  let b := (c ∪ x.data).insert a w
  have ca : a ∉ c := fun h => ct a h (Finmap.mem_insert.mpr (.inl rfl))
  have cd : c.Disjoint (x.data ∪ frame) := fun i h k => ct _ h (Finmap.mem_insert.mpr (.inr k))
  have no : a ∉ c ∪ x.data := by simp [ca, da]
  have bf := rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp cd).2, d⟩
  have final : t.heap = b ∪ frame := by
    rw [out, ← insert_right cd ca, ← rows_union_assoc, rows_insert_union fresh]
  have sep' : b.Disjoint frame := rows_disjoint_insert_left bf fresh
  have outside : r ∉ b.keys := by
    obtain ⟨_, rd, _⟩ := link
    exact fun h => sep' r (Finmap.mem_keys.mp h) (Finmap.mem_of_lookup_eq_some rd)
  refine ⟨t, b, run, final, sep', ?_, ?_, node.trans ptr⟩
  · rw [final]
    refine ⟨Attached.append_left link sep', _, _, no, rfl, outside, by simp [w, rootsRow],
      by simpa [Spare, w, rootsRow] using spare, x, c, ids, ?_, rfl, ?_, ?_⟩
    · exact ⟨valid, (rows_disjoint_union_right.mp cd).1, by simpa [w, rootsRow] using next, ks, nd⟩
    · simp [w, rootsRow]
    · simp [w, rootsRow]
  · intro v z read rd
    obtain rfl := Option.some.inj (read.symm.trans old)
    rw [show b = _ from rfl, Finmap.lookup_insert] at rd
    obtain rfl := Option.some.inj rd
    simp [w, rootsRow]

end DCH.Unified.Bootstrap.Functor
