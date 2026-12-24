module

public import DCH.Unified.Bootstrap.Functor.Batch
import Mathlib.Tactic

/-! Static conditions at a rank boundary. The incoming block, its tree,
journal and all fresh addresses are quantified only after this split. -/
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

structure TierSplit (J : PhysJoinDelete M) (b : TicketBook) (tk : ℕ → ℕ) (ts : Rows 12)
    (q : Payload j) (l : Tier j) where
  frame : Rows 12
  other : Rows 12
  cells : Rows 12
  row : Fin 12 → Word
  read : frame.lookup q.cursor = some row
  next : row 2 = .ptr l.next
  link : row 0 = firstSlot l.peers
  heap : SliceHeap q.rest (chunkPart l.peers) (blockPart l.peers) other cells frame
  residual : other ∪ frame.insert q.cursor (clearBucket row) = l.rest
  peers : Peers J b tk ts.keys l.peers (blockPart l.peers) (chunkPart l.peers) cells
  apart : ∀ w ∈ l.peers, Disjoint q.live w.live
  closed : Closed10 ((ts ∪ other).keys ∪ (l.after q).handles) (ts ∪ other)

theorem Peers.pack {vs : List (Slot j)}
    (peers : Peers J b dir.tkAddr ts.keys vs blocks old cells)
    (book : TicketRep12 ts b rt cnt pow hd dir)
    (sep : blocks.Disjoint ((ts ∪ other) ∪ (cells ∪ frame)))
    (bf : (ts ∪ other).Disjoint (cells ∪ frame))
    (closed : Closed10 ((ts ∪ other).keys ∪ queueHandles (vs.map Slot.operand)) (ts ∪ other)) :
    Queue12 J (ticketDir b dir.tkAddr) (historySet vs) (ts ∪ other) (cells ∪ frame)
      (vs.map Slot.operand) blocks ∧
    RetireQueue J b dir.tkAddr ts.keys (blocks ∪ ((ts ∪ other) ∪ (cells ∪ frame))) vs old := by
  have left (i) (mem : i ∈ queueIds (vs.map Slot.operand)) :
      (cells ∪ frame).lookup i = cells.lookup i :=
    Finmap.lookup_union_left (peers.links.mem mem)
  refine ⟨⟨peers.owned, peers.apart, peers.links.mono left, peers.unique, sep, bf,
    stored_dir book other peers.dom, closed⟩, retire_move peers.retire ?_⟩
  intro i mem
  have hit : i ∈ cells ∪ frame := Finmap.mem_union.mpr (.inl (peers.links.mem mem))
  rw [Finmap.lookup_union_right (fun h => sep i h (Finmap.mem_union.mpr (.inr hit))),
    Finmap.lookup_union_right (fun h => bf i h hit), left i mem]

theorem TierSplit.slice (data : TierSplit J b dir.tkAddr ts q l)
    (book : TicketRep12 ts b rt cnt pow hd dir)
    (pos : 0 < q.weight) (chunks : q.chunks.flatten = UpperChain q.live)
    (hold : Holding J b dir.tkAddr ts d q s z o c cs) :
    Nonempty (RankSlice J b dir.tkAddr ts q l s z o c) := by
  have post := enqueue_heap hold data.heap data.read
  have all := batch_peers hold book post data.peers data.link pos chunks data.apart
  have handles : queueHandles ((batch J q l s z o).map Slot.operand) = (l.after q).handles := by
    simp [batch, queueHandles, Slot.operand, Tier.after, hold.handles]
  obtain ⟨queue, retire⟩ := all.pack book post.queue post.base (by rw [handles]; exact data.closed)
  exact ⟨⟨data.row, post.read, data.next, _, _, _, _, _, _, data.residual, queue, retire, post.heap,
    post.dis, post.trees, post.tickets, post.cellsDis, all.keysEq, all.dom⟩⟩

end DCH.Unified.Bootstrap.Functor
