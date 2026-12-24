module

public import DCH.Unified.Bootstrap.Functor.Partition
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

variable {m a : Rows 12} {vs ws : List (Slot j)} {keys : Finset ℕ}

def pieces (vs : List (Slot j)) := chunkPart vs ∪ blockPart vs

theorem slot_parts (rep : Slots12 J b tk keys m vs a) :
    a = pieces vs ∧ (chunkPart vs).Disjoint (blockPart vs) ∧
    vs.Pairwise (fun v w => v.chunkRows.Disjoint w.chunkRows) ∧
    vs.Pairwise (fun v w => v.blockRows.Disjoint w.blockRows) := by
  induction rep with
  | nil => simp [pieces, chunkPart, blockPart, rows_disjoint_iff_keys]
  | @cons v vs a st lk dc db tail ih =>
    obtain ⟨eq, sep, trees, blocks⟩ := ih
    have pair (w) (mem : w ∈ vs) :
        v.chunkRows.Disjoint w.chunkRows ∧ v.blockRows.Disjoint w.blockRows := by
      obtain ⟨_, _, rest, heap, _⟩ := tail.focus mem
      rw [heap] at dc db
      simp only [rows_disjoint_union_right] at dc db
      exact ⟨dc.2.2.1, db.1⟩
    rw [eq] at dc db ⊢
    simp only [pieces, chunkPart, blockPart, rows_disjoint_union_right,
      rows_disjoint_union_left, List.pairwise_cons] at dc db ⊢
    refine ⟨?_, ⟨⟨dc.1, rows_disjoint_comm db.1⟩, dc.2.2, sep⟩,
      ⟨fun w h => (pair w h).1, trees⟩, fun w h => (pair w h).2, blocks⟩
    rw [swap_left db.1]
    simp only [rows_union_assoc]

theorem split_slots (rep : Slots12 J b tk keys m (vs ++ ws) a) :
    a = chunkPart vs ∪ (blockPart vs ∪ pieces ws) ∧
    (chunkPart vs).Disjoint (blockPart vs ∪ pieces ws) ∧
    (blockPart vs).Disjoint (pieces ws) ∧ Slots12 J b tk keys m ws (pieces ws) := by
  induction vs generalizing a with
  | nil =>
    rw [List.nil_append] at rep
    have eq := (slot_parts rep).1
    subst a
    simpa [chunkPart, blockPart, rows_disjoint_iff_keys] using rep
  | cons v vs ih =>
    rw [List.cons_append] at rep
    cases rep with
    | @cons _ _ rest st lk dc db tail =>
      obtain ⟨eq, sep, dis, sub⟩ := ih tail
      rw [eq] at dc db ⊢
      simp only [chunkPart, blockPart, rows_disjoint_union_left, rows_disjoint_union_right] at dc db sep ⊢
      refine ⟨?_, ⟨⟨⟨dc.1, rows_disjoint_comm db.1⟩, dc.2.2.1, sep.1⟩, dc.2.2.2, sep.2⟩,
        ⟨db.2.2, dis⟩, sub⟩
      rw [swap_left db.1]
      simp only [rows_union_assoc]

theorem split_peers {k : ℕ} {cells : Rows 12}
    (rep : Slots12 J b tk keys m (vs ++ ws) a) (rank : BucketLinks m k vs)
    (live : vs.Pairwise (fun x y => Disjoint x.live y.live)) (unique : (ids vs).Nodup)
    (sub : ∀ i ∈ ids vs, cells.lookup i = m.lookup i)
    (same : cells.keys = (ids vs).toFinset) :
    Peers J b tk keys vs (blockPart vs) (chunkPart vs) cells := by
  have parts := slot_parts rep
  apply extract_peers rank _ (List.pairwise_append.mp parts.2.2.2).1
    (List.pairwise_append.mp parts.2.2.1).1 live unique sub same
  intro v hv
  have st := rep.focus (List.mem_append_left _ hv)
  exact ⟨st.1, st.2.1⟩

end DCH.Unified.Bootstrap.Functor
