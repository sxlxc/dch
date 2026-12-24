module

public import DCH.Unified.Bootstrap.Functor.PeerExtract
import Mathlib.Tactic

/-! Exchange the incoming block and the ticket bank with the old peer
trees. The cursor belongs to the frame of the merger, while the new
temporary descriptor belongs to the queue. -/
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

theorem swap_left {a b : Rows 12} (sep : a.Disjoint b) (tail : Rows 12) :
    a ∪ (b ∪ tail) = b ∪ (a ∪ tail) := by
  rw [← rows_union_assoc, rows_union_comm sep, rows_union_assoc]

structure SliceHeap (rest old blocks other cells frame : Rows 12) : Prop where
  heap : rest = old ∪ (blocks ∪ (other ∪ (cells ∪ frame)))
  trees : old.Disjoint (blocks ∪ (other ∪ (cells ∪ frame)))
  block : blocks.Disjoint (other ∪ (cells ∪ frame))
  extra : other.Disjoint (cells ∪ frame)
  desc : cells.Disjoint frame

structure Enqueued (s : AddStore J) (q : Payload j) (z : Operand) (ts c o old blocks other cells frame : Rows 12)
    (r : Fin 12 → Word) : Prop where
  read : s.heap.lookup q.cursor = some r
  fresh : scratchAddr J s ∉ cells
  heap : (s.heap.insert q.cursor (clearBucket r)).insert (scratchAddr J s) (incoming J s (r 0)) =
    c ∪ ((o ∪ old) ∪ ((z.rows ∪ blocks) ∪ ((ts ∪ other) ∪
      (cells.insert (scratchAddr J s) (incoming J s (r 0)) ∪ frame.insert q.cursor (clearBucket r)))))
  dis : c.Disjoint ((o ∪ old) ∪ ((z.rows ∪ blocks) ∪ ((ts ∪ other) ∪
      (cells.insert (scratchAddr J s) (incoming J s (r 0)) ∪ frame.insert q.cursor (clearBucket r)))))
  trees : (o ∪ old).Disjoint ((z.rows ∪ blocks) ∪ ((ts ∪ other) ∪
      (cells.insert (scratchAddr J s) (incoming J s (r 0)) ∪ frame.insert q.cursor (clearBucket r))))
  queue : (z.rows ∪ blocks).Disjoint ((ts ∪ other) ∪
      (cells.insert (scratchAddr J s) (incoming J s (r 0)) ∪ frame.insert q.cursor (clearBucket r)))
  base : (ts ∪ other).Disjoint
      (cells.insert (scratchAddr J s) (incoming J s (r 0)) ∪ frame.insert q.cursor (clearBucket r))
  tickets : ts.Disjoint (other ∪ frame.insert q.cursor (clearBucket r))
  cellsDis : (cells.insert (scratchAddr J s) (incoming J s (r 0))).Disjoint (frame.insert q.cursor (clearBucket r))
  chunks : o.Disjoint old
  blocksDis : z.rows.Disjoint blocks

theorem at_right {a b : Rows 12} (d : a.Disjoint b) {i w} (rd : b.lookup i = some w) :
    (a ∪ b).lookup i = some w := by
  rw [Finmap.lookup_union_right (fun m => d _ m (Finmap.mem_of_lookup_eq_some rd)), rd]

theorem SliceHeap.expose (hold : Holding J b tk ts d q s z o c cs)
    (h : SliceHeap q.rest old blocks other cells frame) :
    s.heap = c ∪ ((o ∪ old) ∪ ((z.rows ∪ blocks) ∪ ((ts ∪ other) ∪ (cells ∪ frame)))) ∧
    c.Disjoint ((o ∪ old) ∪ ((z.rows ∪ blocks) ∪ ((ts ∪ other) ∪ (cells ∪ frame)))) ∧
    (o ∪ old).Disjoint ((z.rows ∪ blocks) ∪ ((ts ∪ other) ∪ (cells ∪ frame))) ∧
    (z.rows ∪ blocks).Disjoint ((ts ∪ other) ∪ (cells ∪ frame)) ∧
    (ts ∪ other).Disjoint (cells ∪ frame) ∧ o.Disjoint old ∧ z.rows.Disjoint blocks := by
  have cp := hold.sep
  have op := hold.trees
  have bp := hold.blocks
  have tp := hold.tickets
  rw [h.heap] at cp op bp tp
  simp only [rows_disjoint_union_right] at cp op bp tp
  have tOld := tp.1
  have zOld := bp.2.1
  have tBlock := tp.2.1
  have zt := bp.1
  have ot := h.trees
  have ab := h.block
  have ex := h.extra
  refine ⟨?_, ?_⟩
  · rw [hold.heap, h.heap, swap_left zOld, swap_left tOld, swap_left (rows_disjoint_comm zt),
      swap_left tBlock]
    simp only [rows_union_assoc]
  simp only [rows_disjoint_union_left] at ⊢
  simp only [rows_disjoint_union_right] at ot ab ex ⊢
  have nod := rows_disjoint_comm zOld
  have nots := rows_disjoint_comm tOld
  have nob := rows_disjoint_comm tBlock
  exact ⟨⟨⟨cp.1, cp.2.2.2.1⟩, ⟨cp.2.2.1, cp.2.2.2.2.1⟩, ⟨cp.2.1, cp.2.2.2.2.2.1⟩,
    cp.2.2.2.2.2.2⟩, ⟨⟨⟨op.2.1, op.2.2.2.1⟩, ⟨op.1, op.2.2.2.2.1⟩, op.2.2.2.2.2⟩,
    ⟨⟨nod, ot.1⟩, ⟨nots, ot.2.1⟩, ot.2.2⟩⟩,
    ⟨⟨⟨zt, bp.2.2.2.1⟩, bp.2.2.2.2⟩, ⟨⟨nob, ab.1⟩, ab.2⟩⟩,
    ⟨tp.2.2.2, ex⟩, op.2.2.1, bp.2.2.1⟩

end DCH.Unified.Bootstrap.Functor
