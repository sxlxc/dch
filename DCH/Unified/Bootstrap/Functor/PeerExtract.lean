module

public import DCH.Unified.Bootstrap.Functor.PeerRows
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

def blockPart : List (Slot j) → Rows 12
  | [] => ∅
  | v :: vs => v.blockRows ∪ blockPart vs

def chunkPart : List (Slot j) → Rows 12
  | [] => ∅
  | v :: vs => v.chunkRows ∪ chunkPart vs

def ids (vs : List (Slot j)) := queueIds (vs.map Slot.operand)

theorem ids_eq (vs : List (Slot j)) : ids vs = vs.map Slot.addr := by
  rw [ids, queueIds, List.map_map]; rfl

variable {vs : List (Slot j)} {m cells : Rows 12} {keys : Finset ℕ}

theorem history_mem {p : Point} :
    p ∈ historySet vs ↔ ∃ v ∈ vs, p ∈ v.hist := by simp [historySet]

theorem peer_cells {k : ℕ} (rank : BucketLinks m k vs)
    (st : ∀ v ∈ vs, ∃ w, v.Links m w) :
    queueCells m (vs.map Slot.operand) := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨r, rd, _, _, next⟩ := rank.1
    obtain ⟨_, t, rt, root, _, _, _, weight, _⟩ := st v List.mem_cons_self
    obtain rfl := Option.some.inj (rd.symm.trans rt)
    exact ⟨⟨_, rd, root, weight, next.trans (slot_head_eq vs)⟩,
      ih rank.2 (fun w h => st _ (.tail _ h))⟩

theorem peer_trees {k : ℕ} (rank : BucketLinks m k vs)
    (st : ∀ v ∈ vs, Slot.Stored J b tk keys v ∧ ∃ w, v.Links m w)
    (sep : vs.Pairwise (fun x y => x.chunkRows.Disjoint y.chunkRows)) :
    RetireQueue J b tk keys m vs (chunkPart vs) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    obtain ⟨r, rd, _, _, next⟩ := rank.1
    obtain ⟨stored, _, t, rt, _, rb, first, last, _⟩ := st v List.mem_cons_self
    obtain rfl := Option.some.inj (rd.symm.trans rt)
    obtain ⟨dis, tail⟩ := List.pairwise_cons.mp sep
    refine .cons stored rd rb first last (next.trans (slot_head_eq vs)) ?_
      (ih rank.2 (fun w h => st _ (.tail _ h)) tail)
    clear * - dis
    induction vs with
    | nil => simp [chunkPart, rows_disjoint_iff_keys]
    | cons w vs sub =>
      exact rows_disjoint_union_right.mpr ⟨dis _ List.mem_cons_self, sub (fun a h => dis _ (.tail _ h))⟩

theorem peer_blocks (st : ∀ v ∈ vs, Slot.Stored J b tk keys v)
    (sep : vs.Pairwise (fun x y => x.blockRows.Disjoint y.blockRows)) :
    Blocks12 J (ticketDir b tk) (historySet vs) (vs.map Slot.operand) (blockPart vs) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    have s := st _ List.mem_cons_self
    obtain ⟨dis, tail⟩ := List.pairwise_cons.mp sep
    refine .cons s.1 (fun p h => history_mem.mpr ⟨v, List.mem_cons_self, h⟩) s.2.2.2.1 ?_
      (blocks_grow (ih (fun w h => st _ (.tail _ h)) tail) ?_)
    · clear st tail ih sep
      induction vs with
      | nil => simp [blockPart, rows_disjoint_iff_keys]
      | cons w vs sub =>
        exact rows_disjoint_union_right.mpr ⟨dis _ List.mem_cons_self, sub (fun a h => dis _ (.tail _ h))⟩
    · intro p mem
      obtain ⟨w, hw, live⟩ := history_mem.mp mem
      exact history_mem.mpr ⟨w, .tail _ hw, live⟩

theorem extract_peers {k : ℕ} (rank : BucketLinks m k vs)
    (st : ∀ v ∈ vs, Slot.Stored J b tk keys v ∧ ∃ w, v.Links m w)
    (blocks : vs.Pairwise (fun x y => x.blockRows.Disjoint y.blockRows))
    (trees : vs.Pairwise (fun x y => x.chunkRows.Disjoint y.chunkRows))
    (live : vs.Pairwise (fun x y => Disjoint x.live y.live)) (unique : (ids vs).Nodup)
    (sub : ∀ i ∈ ids vs, cells.lookup i = m.lookup i)
    (same : cells.keys = (ids vs).toFinset) :
    Peers J b tk keys vs (blockPart vs) (chunkPart vs) cells := by
  refine ⟨peer_blocks (fun v h => (st v h).1) blocks, List.pairwise_map.mpr live,
    (peer_cells rank (fun v h => (st v h).2)).mono sub,
    retire_move (peer_trees rank st trees) sub, same, unique, ?_⟩
  intro p hp
  obtain ⟨v, mem, hit⟩ := history_mem.mp hp
  exact ((st v mem).1.2.2.2.2 p hit).1

end DCH.Unified.Bootstrap.Functor
