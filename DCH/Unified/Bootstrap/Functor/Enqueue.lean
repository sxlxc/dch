module

public import DCH.Unified.Bootstrap.Functor.SliceHeap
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

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {old blocks other cells frame : Rows 12} {r : Fin 12 → Word}

theorem disjoint_put {a b : Rows 12} (h : a.Disjoint b)
    {i : ℕ} (mem : i ∈ b) (w : Fin 12 → Word) : a.Disjoint (b.insert i w) :=
  rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm h) (fun e => h i e mem))

theorem update_tail {a cells frame : Rows 12}
    (h : a.Disjoint (cells ∪ frame)) {i g : ℕ}
    (mem : i ∈ frame) (fresh : g ∉ a) (u v : Fin 12 → Word) :
    a.Disjoint (cells.insert g u ∪ frame.insert i v) :=
  rows_disjoint_union_right.mpr ⟨rows_disjoint_comm
    (rows_disjoint_insert_left (rows_disjoint_comm (rows_disjoint_union_right.mp h).1) fresh),
    disjoint_put (rows_disjoint_union_right.mp h).2 mem v⟩

theorem enqueue_heap (hold : Holding J b tk ts d q s z o c cs)
    (h : SliceHeap q.rest old blocks other cells frame)
    (read : frame.lookup q.cursor = some r) :
    Enqueued s q z ts c o old blocks other cells frame r := by
  obtain ⟨heap, dis, trees, queue, base, dc, db⟩ := h.expose hold
  let g := scratchAddr J s
  let row := incoming J s (r 0)
  let next := clearBucket r
  have fr : g ∉ s.heap := fun hit => fresh_notMem _ (Finmap.mem_keys.mpr hit)
  rw [heap] at fr
  rw [Finmap.mem_union, not_or] at fr
  obtain ⟨fc, fr⟩ := fr
  rw [Finmap.mem_union, not_or] at fr
  obtain ⟨fo, fr⟩ := fr
  rw [Finmap.mem_union, not_or] at fr
  obtain ⟨fb, fr⟩ := fr
  rw [Finmap.mem_union, not_or] at fr
  obtain ⟨ft, fr⟩ := fr
  rw [Finmap.mem_union, not_or] at fr
  have mem := Finmap.mem_of_lookup_eq_some read
  have cf := h.desc
  have hd := at_right cf read
  have hb := at_right base hd
  have hq := at_right queue hb
  have ht := at_right trees hq
  have hc := at_right dis ht
  have left {a b : Rows 12} (sep : a.Disjoint b) {i} (rd : b.lookup q.cursor = some i) :
      q.cursor ∉ a := fun hit => sep _ hit (Finmap.mem_of_lookup_eq_some rd)
  have df := left cf read
  have out : g ∉ frame.insert q.cursor next := by
    rw [Finmap.mem_insert]
    exact fun e => fr.2 (e.elim (fun eq => eq.symm ▸ mem) id)
  have ts' := hold.tickets
  rw [h.heap] at ts'
  have dt := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp ts').2).2
  refine ⟨heap.symm ▸ hc, fr.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, dc, db⟩
  · rw [heap, append_row (left dis ht), append_row (left trees hq), append_row (left queue hb),
      append_row (left base hd), append_row df, append_row fc, append_row fo,
      append_row fb, append_row ft, rows_insert_union out]
  · simp only [rows_disjoint_union_right] at dis ⊢
    exact ⟨dis.1, dis.2.1, dis.2.2.1, rows_disjoint_union_right.mp
      (update_tail (rows_disjoint_union_right.mpr dis.2.2.2) mem fc row next)⟩
  · simp only [rows_disjoint_union_right] at trees ⊢
    exact ⟨trees.1, trees.2.1, rows_disjoint_union_right.mp
      (update_tail (rows_disjoint_union_right.mpr trees.2.2) mem fo row next)⟩
  · simp only [rows_disjoint_union_right] at queue ⊢
    exact ⟨queue.1, rows_disjoint_union_right.mp
      (update_tail (rows_disjoint_union_right.mpr queue.2) mem fb row next)⟩
  · exact update_tail base mem ft row next
  · simp only [rows_disjoint_union_right] at dt
    exact rows_disjoint_union_right.mpr ⟨dt.1, disjoint_put dt.2.2 mem next⟩
  · exact rows_disjoint_insert_left (disjoint_put cf mem next) out

end DCH.Unified.Bootstrap.Functor
