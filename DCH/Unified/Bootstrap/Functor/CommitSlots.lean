module

public import DCH.Unified.Bootstrap.Functor.CommitRows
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


variable {b : TicketBook} {tk : ℕ → ℕ} {keys : Finset ℕ} {m rows rest : Rows 12}
  {vs : List (Slot j)} {rs : List (List (Slot j))} {v w : Slot j} {r : Fin 12 → Word} {i : ℕ}


structure Replacement (J : PhysJoinDelete M) (b : TicketBook) (tk : ℕ → ℕ) (keys : Finset ℕ)
    (m : Rows 12) (vs : List (Slot j)) (v : Slot j) (rows rest : Rows 12) : Prop where
  split : rows = v.blockRows ∪ (v.chunkRows ∪ rest)
  block : v.blockRows.Disjoint (v.chunkRows ∪ rest)
  chunk : v.chunkRows.Disjoint rest
  commit : ∀ w : Slot j, w.addr = v.addr → w.root = v.root → w.weight = v.weight →
    Slot.Stored J b tk keys w → w.chunkRows.Disjoint (w.blockRows ∪ rest) →
    w.blockRows.Disjoint rest → Slots12 J b tk keys (committed m w)
      (vs.map (changeSlot v w)) (w.chunkRows ∪ (w.blockRows ∪ rest))

theorem replace_slot (slots : Slots12 J b tk keys m vs rows)
    (mem : v ∈ vs) (unique : (vs.map Slot.addr).Nodup) (nd : (vs.map Slot.route).Nodup) :
    ∃ rest, Replacement J b tk keys m vs v rows rest := by
  induction slots with
  | nil => contradiction
  | @cons a vs rows stored links dc db tail ih =>
    obtain ⟨out, ua⟩ := List.nodup_cons.mp unique
    obtain ⟨no, ur⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | hv
    · obtain ⟨cb, cr⟩ := rows_disjoint_union_right.mp dc
      refine ⟨rows, swap_left cb rows, rows_disjoint_union_right.mpr ⟨rows_disjoint_comm cb, db⟩, cr, ?_⟩
      intro w addr root weight st wc wb
      rw [List.map_cons, unchanged_list no, show changeSlot v w v = w from ite_eq_left rfl]
      refine .cons st (commit_links links addr root weight) wc wb (relocate_slots tail ?_)
      intro y hy r rd
      have ne : y.addr ≠ w.addr := fun e => out (List.mem_map.mpr ⟨y, hy, e.trans addr⟩)
      exact ⟨_, (commit_other ne).trans rd, fun _ _ => rfl⟩
    obtain ⟨rest, h⟩ := ih hv ua ur
    have diff : a.addr ≠ v.addr := fun e => out (List.mem_map.mpr ⟨v, hv, e.symm⟩)
    have route : a.route ≠ v.route := fun e => no (List.mem_map.mpr ⟨v, hv, e.symm⟩)
    have eq := h.split
    rw [eq] at dc db
    simp only [rows_disjoint_union_right] at dc db
    refine ⟨a.chunkRows ∪ (a.blockRows ∪ rest), ?_, ?_, ?_, ?_⟩
    · rw [eq, swap_left db.1, swap_left dc.2.1, swap_left db.2.1, swap_left dc.2.2.1]
    · simp only [rows_disjoint_union_right]
      exact ⟨(rows_disjoint_union_right.mp h.block).1, rows_disjoint_comm dc.2.1,
        rows_disjoint_comm db.1, (rows_disjoint_union_right.mp h.block).2⟩
    · exact rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dc.2.2.1,
        rows_disjoint_union_right.mpr ⟨rows_disjoint_comm db.2.1, h.chunk⟩⟩
    · intro w addr root weight st wc wb
      simp only [rows_disjoint_union_right] at wc wb
      have rec_ := h.commit w addr root weight st (rows_disjoint_union_right.mpr ⟨wc.1, wc.2.2.2⟩) wb.2.2
      rw [List.map_cons, show changeSlot v w a = a from ite_eq_right route,
        swap_left wb.1, swap_left wc.2.1, swap_left wb.2.1, swap_left wc.2.2.1]
      refine .cons stored ?_ ?_ ?_ rec_
      · rw [same_first (change_addr addr hv ur)]
        obtain ⟨r, rd, rest⟩ := links
        exact ⟨_, (commit_other (addr.symm ▸ diff)).trans rd, rest⟩
      · simp only [rows_disjoint_union_right]
        exact ⟨dc.1, rows_disjoint_comm wc.2.1, rows_disjoint_comm wb.1, dc.2.2.2⟩
      · simp only [rows_disjoint_union_right]
        exact ⟨rows_disjoint_comm wc.2.2.1, rows_disjoint_comm wb.2.1, db.2.2⟩

end DCH.Unified.Bootstrap.Functor
