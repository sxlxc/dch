module

public import DCH.Unified.Bootstrap.Functor.ZoneClosure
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


def targetGroups (l : Layout j) (todo : List (List (Slot j))) := todo ++ pending l.ranks

def region (l : Layout j) (z : AddStore J) (todo : List (List (Slot j))) :=
  suffixKeys l (scratchAddr J z) (cellAddr J z) (targetGroups l todo).flatten

def clearedAt (m : Rows 12) (used : List ℕ) (i : ℕ) :=
  if i ∈ used then (m.lookup i).map clearBucket else m.lookup i

structure CarryState
    (a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
      (x.layout.owned ∪ (x.rest ∪ f)) s)
    (site : AddSite x.layout.metadata ts (newAddr u dir p))
    (pre todo : List (List (Slot j))) (used todoIds : List ℕ) (q : Payload j) (m : Rows 12) : Prop where
  groups : consumed x.layout.ranks = pre ++ todo
  idsEq : site.ids = used ++ todoIds
  len : used.length = pre.length
  rank : RankPrefix x.layout.metadata (degree j) q.cursor todoIds site.stop site.size
  live : q.live = {p} ∪ rankLive pre
  handles : q.handles = {a.handle} ∪ queueHandles (pre.flatten.map Slot.operand)
  keys : m.keys = region x.layout a.v todo ∪ controls x.layout
  rows : ∀ i ∈ m.keys, m.lookup i = clearedAt (bookRows a.v site) used i
  heap : q.rest = rankRows (pieces (targetGroups x.layout todo).flatten) m x.rest f
  apart : RankHeap (pieces (targetGroups x.layout todo).flatten) m x.rest f

theorem CarryState.ranks (st : CarryState a site pre todo used todoIds q m) :
    x.layout.ranks = pre ++ targetGroups x.layout todo := by
  rw [cut_ranks x.layout.ranks, st.groups, List.append_assoc]; rfl

theorem CarryState.slots (st : CarryState a site pre todo used todoIds q m)
    (ok : Valid J cp u x amount) :
    Slots12 J u.book x.dir.tkAddr x.tickets.keys x.layout.metadata
      (targetGroups x.layout todo).flatten (pieces (targetGroups x.layout todo).flatten) := by
  have rep := ok.primary.slots
  rw [st.ranks, List.flatten_append] at rep
  exact (split_slots rep).2.2.2

theorem seed_reservation (a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts
    x.layout.metadata (x.layout.owned ∪ (x.rest ∪ f)) s)
    (site : AddSite x.layout.metadata ts (newAddr u dir p)) : Reserved a.v site := by
  apply reservation
  intro i h
  rw [a.heap]; exact Finmap.mem_union.mpr (.inl h)

theorem carry_start (ok : Valid J cp u x amount) (loc : Located u x p dir site)
    (rf : x.rest.Disjoint f) (ofr : x.layout.owned.Disjoint (x.rest ∪ f)) :
    CarryState a site [] (consumed x.layout.ranks) [] site.ids (a.start J site) (bookRows a.v site) := by
  have res := seed_reservation a site
  have eq : targetGroups x.layout (consumed x.layout.ranks) = x.layout.ranks :=
    (cut_ranks _).symm
  have piecesEq : pieces (targetGroups x.layout (consumed x.layout.ranks)).flatten = x.layout.owned := by
    rw [eq, (slot_parts ok.primary.slots).1.symm]
  have dis : (bookRows a.v site).Disjoint (x.layout.owned ∪ (x.rest ∪ f)) := by
    have md := a.sep
    simp only [rows_disjoint_union_right] at md
    have sub : ∀ i ∈ x.layout.owned ∪ (x.rest ∪ f), i ∈ a.v.heap := by
      intro i hi; rw [a.heap]
      simp only [Finmap.mem_union] at hi ⊢
      tauto
    rw [rows_disjoint_iff_keys, res.keys, Finset.disjoint_insert_left, Finset.disjoint_insert_left]
    refine ⟨fun h => fresh_notMem _ (Finmap.mem_keys.mpr
      (Finmap.mem_insert.mpr (.inr (sub _ (Finmap.mem_keys.mp h))))),
      fun h => fresh_notMem _ (Finmap.mem_keys.mpr (sub _ (Finmap.mem_keys.mp h))), ?_⟩
    rw [← rows_disjoint_iff_keys]
    simp only [rows_disjoint_union_right]
    exact md.2.2.2.2
  obtain ⟨sep, right⟩ := rows_disjoint_union_right.mp dis
  refine ⟨rfl, rfl, rfl, loc.prefixPath, (Finset.union_empty _).symm, (Finset.union_empty _).symm,
    ?_, fun i _ => by simp [clearedAt], ?_, ?_⟩
  · rw [region, eq, ok.reserve_keys res]
  · rw [piecesEq, rankRows, swap_left (rows_disjoint_comm sep)]; rfl
  · rw [piecesEq]
    exact ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm sep, ofr⟩, right, rf⟩

end DCH.Unified.Bootstrap.Functor
