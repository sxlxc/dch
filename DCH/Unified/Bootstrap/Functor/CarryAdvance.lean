module

public import DCH.Unified.Bootstrap.Functor.CarryCursor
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

variable {p : Point} {t : Mem J S} {out f m : Rows 12}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}
  {a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
    (x.layout.owned ∪ (x.rest ∪ f)) s}
  {pre todo : List (List (Slot j))} {used todoIds : List ℕ}


variable {vs : List (Slot j)} {i : ℕ} {is : List ℕ} {row : Fin 12 → Word}
  {cells kept headerRows : Rows 12}

theorem CarryState.split (st : CarryState a site pre (vs :: todo) used todoIds q m)
    (ok : Valid J cp u x amount) :
    ∃ cells kept headers, ThreeParts m cells kept headers (ids vs).toFinset
      (region x.layout a.v todo) (controls x.layout) := by
  have zones := ok.zones (seed_reservation a site)
  have eq : x.layout.ranks.flatten = pre.flatten ++ (vs ++ (targetGroups x.layout todo).flatten) := by
    rw [st.ranks, List.flatten_append]; rfl
  obtain ⟨apart, still⟩ := zones.split eq
  apply split_three _ apart still
  rw [st.keys]
  simp only [region, suffixKeys, targetGroups, List.cons_append, List.flatten_cons, ids_eq,
    List.map_append, List.toFinset_append, Finset.union_assoc]

theorem CarryState.updated (st : CarryState a site pre (vs :: todo) used todoIds q m)
    (part : ThreeParts m cells kept headerRows (ids vs).toFinset
      (region x.layout a.v todo) (controls x.layout))
    (mem : q.cursor ∈ controls x.layout) (miss : q.cursor ∉ used) (rd : m.lookup q.cursor = some row) :
    let m' := kept ∪ headerRows.insert q.cursor (clearBucket row)
    ∀ i ∈ m'.keys, m'.lookup i = clearedAt (bookRows a.v site) (used ++ [q.cursor]) i := by
  obtain ⟨keys, read, same, _⟩ := part.dropFirst (r := clearBucket row) mem
  dsimp only
  intro i hi
  by_cases e : i = q.cursor
  · subst i
    rw [st.rows _ (Finmap.mem_of_lookup_eq_some rd), clearedAt, ite_eq_right miss] at rd
    rw [read, clearedAt, ite_eq_left (by simp), rd]; rfl
  rw [keys] at hi
  have old : i ∈ m.keys := by
    rw [part.heap, Finmap.keys_union, Finmap.keys_union, part.second.footprint, part.third.footprint]
    exact Finset.mem_union_right _ hi
  rw [same i hi e, st.rows _ old]
  simp [clearedAt, e]

theorem CarryState.apart_live (st : CarryState a site pre (vs :: todo) used todoIds q m)
    (ok : Valid J cp u x amount) (fresh : p ∉ u.data.live) :
    ∀ w ∈ vs, Disjoint q.live w.live := by
  have sep := ok.slots_apart
  rw [st.ranks, List.flatten_append, List.pairwise_append] at sep
  intro w hw
  have mem : w ∈ (targetGroups x.layout (vs :: todo)).flatten := List.mem_append_left _ hw
  rw [st.live, Finset.disjoint_union_left]
  refine ⟨Finset.disjoint_singleton_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro h
    apply fresh
    rw [ok.lines, st.ranks]
    exact rankLive_mem.mpr ⟨w, by rw [List.flatten_append]; exact List.mem_append_right _ mem, h⟩
  · intro z hz h
    obtain ⟨v, hv, own⟩ := rankLive_mem.mp hz
    exact Finset.disjoint_left.mp (sep.2.2 _ hv w mem) own h

theorem CarryState.advance (st : CarryState a site pre (vs :: todo) used todoIds q m)
    (ok : Valid J cp u x amount)
    (part : ThreeParts m cells kept headerRows (ids vs).toFinset
      (region x.layout a.v todo) (controls x.layout))
    (mem : q.cursor ∈ controls x.layout) (miss : q.cursor ∉ used) (rd : m.lookup q.cursor = some row)
    (curr : todoIds = q.cursor :: is) (rank : RankPrefix x.layout.metadata (degree j) i is site.stop site.size)
    (r : Tournament.Route (epochHeight j)) (event : Promotion) :
    let m' := kept ∪ headerRows.insert q.cursor (clearBucket row)
    let A := pieces (targetGroups x.layout todo).flatten
    let other := keptRows A kept x.rest
    let l : Tier j := ⟨vs, r, i, rankRows A m' x.rest f, 0, event⟩
    SliceHeap q.rest (chunkPart vs) (blockPart vs) other cells (headerRows ∪ f) ∧
    other ∪ (headerRows ∪ f).insert q.cursor (clearBucket row) = l.rest ∧
    CarryState a site (pre ++ [vs]) todo (used ++ [q.cursor]) is (l.after q) m' := by
  have rep := st.slots ok
  change Slots12 _ _ _ _ _ (vs ++ (targetGroups x.layout todo).flatten) _ at rep
  obtain ⟨eq, trees, blocks, _⟩ := split_slots rep
  have apart := st.apart
  have heap := st.heap
  rw [eq] at apart heap
  obtain ⟨post, rows⟩ := apart.next part mem (clearBucket row)
  refine ⟨heap.symm ▸ apart.split part trees blocks, rows, ?_⟩
  refine ⟨by rw [st.groups, List.append_assoc, List.singleton_append],
    by rw [st.idsEq, curr, List.append_assoc, List.singleton_append],
    by simp [st.len], rank, ?_, ?_, (part.dropFirst mem).1, st.updated part mem miss rd, rfl, post⟩
  · change q.live ∪ queueLive (vs.map Slot.operand) = _
    rw [st.live, rank_append, rank_cons]
    simp [rankLive, queueLive]
  · change q.handles ∪ queueHandles (vs.map Slot.operand) = _
    rw [st.handles, List.flatten_append, List.flatten_singleton, handle_append, Finset.union_assoc]

end DCH.Unified.Bootstrap.Functor
