module

public import DCH.Unified.Bootstrap.Functor.Enqueue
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
  {keys : Finset ℕ} {v : Slot j} {vs : List (Slot j)}

theorem Peers.cons (peers : Peers J b tk keys vs blocks old cells)
    (st : Slot.Stored J b tk keys v) (fresh : v.addr ∉ cells)
    (db : v.blockRows.Disjoint blocks) (dc : v.chunkRows.Disjoint old)
    (apart : ∀ w ∈ vs, Disjoint v.live w.live)
    (queue : v.operand.atRow r (slotHead vs))
    (rb : r 1 = v.rb) (first : r 3 = v.first) (last : r 4 = v.last) :
    Peers J b tk keys (v :: vs) (v.blockRows ∪ blocks) (v.chunkRows ∪ old) (cells.insert v.addr r) := by
  have key (k) (mem : k ∈ ids vs) : k ∈ cells :=
    Finmap.mem_keys.mp (peers.keysEq.symm ▸ List.mem_toFinset.mpr mem)
  have keep (k) (mem : k ∈ ids vs) : (cells.insert v.addr r).lookup k = cells.lookup k :=
    Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ key k mem))
  refine ⟨.cons st.1 ?_ st.2.2.2.1 db (blocks_grow peers.owned ?_),
    List.pairwise_cons.mpr ⟨?_, peers.apart⟩,
    ⟨⟨_, Finmap.lookup_insert _, queue⟩, peers.links.mono keep⟩,
    .cons st (Finmap.lookup_insert _) rb first last queue.2.2 dc (retire_move peers.retire keep),
    ?_, List.nodup_cons.mpr ⟨fun m => fresh (key _ m), peers.unique⟩, ?_⟩
  · exact fun _ h => history_mem.mpr ⟨v, List.mem_cons_self, h⟩
  · intro p hp
    obtain ⟨a, ha, live⟩ := history_mem.mp hp
    exact history_mem.mpr ⟨a, .tail _ ha, live⟩
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    exact apart w hw
  · rw [PolyNavAlloc.rows_keys_insert, peers.keysEq]; simp [queueIds, Slot.operand]
  · intro p hp
    obtain ⟨w, hw, hit⟩ := history_mem.mp hp
    rcases List.mem_cons.mp hw with rfl | tail
    · exact (st.2.2.2.2 p hit).1
    · exact peers.dom p (history_mem.mpr ⟨w, tail, hit⟩)

theorem batch_peers (hold : Holding J b dir.tkAddr ts d q s z o c cs)
    (book : TicketRep12 ts b rt cnt pow hd dir)
    (post : Enqueued s q z ts c o old blocks other cells frame r)
    (peers : Peers J b dir.tkAddr ts.keys l.peers blocks old cells)
    (link : r 0 = firstSlot l.peers)
    (pos : 0 < q.weight) (chunks : q.chunks.flatten = UpperChain q.live)
    (apart : ∀ w ∈ l.peers, Disjoint q.live w.live) :
    Peers J b dir.tkAddr ts.keys (batch J q l s z o)
      (z.rows ∪ blocks) (o ∪ old) (cells.insert (scratchAddr J s) (incoming J s (r 0))) := by
  refine peers.cons (incoming_stored (l := l) hold book pos chunks)
    post.fresh post.blocksDis post.chunks ?_ ?_ ?_ ?_ ?_
  · intro w hw
    change Disjoint z.live w.live
    rw [hold.live]; exact apart w hw
  · simp [Operand.atRow, Slot.operand, incoming, hold.root, hold.mass, link, slot_head_eq]
  all_goals simp [incoming]

end DCH.Unified.Bootstrap.Functor
