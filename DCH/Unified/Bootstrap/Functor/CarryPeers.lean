module

public import DCH.Unified.Bootstrap.Functor.CarryClosure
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


variable {vs : List (Slot j)} {cells : Rows 12} {k : ℕ}

def LinksKept (m cells : Rows 12) (vs : List (Slot j)) :=
  ∀ v ∈ vs, ∀ row, m.lookup v.addr = some row → ∃ w, cells.lookup v.addr = some w ∧
    ∀ i : Fin 12, i ≠ 2 → w i = row i

theorem move_bucket (change : LinksKept m cells vs) (links : BucketLinks m k vs) :
    BucketLinks cells k vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨r, read, rank, next, link⟩ := links.1
    obtain ⟨w, rd, keep⟩ := change v List.mem_cons_self _ read
    exact ⟨⟨w, rd, (keep 6 (by decide)).trans rank, (keep 8 (by decide)).trans next,
      (keep 11 (by decide)).trans link⟩, ih (fun v h => change _ (.tail _ h)) links.2⟩

theorem move_descriptor (change : LinksKept m cells vs) {v : Slot j} (mem : v ∈ vs)
    {next} (lk : v.Links m next) : v.Links cells next := by
  obtain ⟨r, rd, root, rb, h, e, weight, tail⟩ := lk
  obtain ⟨w, read, keep⟩ := change _ mem _ rd
  exact ⟨w, read, (keep 0 (by decide)).trans root, (keep 1 (by decide)).trans rb,
    (keep 3 (by decide)).trans h, (keep 4 (by decide)).trans e, (keep 5 (by decide)).trans weight,
    (keep 7 (by decide)).trans tail⟩

theorem CarryState.slotPart (st : CarryState a site pre (vs :: todo) used todoIds q m)
    (ok : Valid J cp u x amount) (loc : Located u x p dir site) (iss : Issued J u x p ts dir t)
    (plan : Planned J a site out) (rank : BucketLinks x.layout.metadata k vs)
    (part : RowPart m cells (ids vs).toFinset) :
    Peers J (u.book.intern p).ret dir.tkAddr out.keys vs (blockPart vs) (chunkPart vs) cells := by
  have change : LinksKept x.layout.metadata cells vs := by
    intro v hv row rd
    have mem : v.addr ∈ (ids vs).toFinset := by
      rw [ids_eq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hv)
    have sub : v.addr ∈ region x.layout a.v (vs :: todo) := by
      apply Finset.mem_union_left
      simp only [targetGroups, List.cons_append, List.flatten_cons, ids_eq, List.map_append,
        List.toFinset_append]
      rw [ids_eq] at mem
      exact Finset.mem_union_left _ mem
    obtain ⟨eq, miss⟩ := st.oldRows ok loc sub
    have ne : v.addr ≠ site.header := by
      rw [loc.header]; exact fun e => miss (by simp [controls, e])
    rw [part.same _ mem, eq]
    rcases (seed_reservation a site).other _ ne _ rd with same | put
    · exact ⟨row, same, fun _ _ => rfl⟩
    · exact ⟨_, put, fun _ h => Function.update_of_ne h ..⟩
  have rep := st.slots ok
  have nd := slot_names ok
  have live := ok.slots_apart
  rw [st.ranks] at nd live
  simp only [targetGroups, List.cons_append, List.flatten_append, List.flatten_cons,
    ids_eq, List.map_append, List.nodup_append, List.pairwise_append] at nd live
  change Slots12 _ _ _ _ _ (vs ++ (targetGroups x.layout todo).flatten) _ at rep
  have parts := slot_parts rep
  refine extract_peers (move_bucket change rank) ?_ (List.pairwise_append.mp parts.2.2.2).1
    (List.pairwise_append.mp parts.2.2.1).1 live.2.1.1 (by rw [ids_eq]; exact nd.2.1.1)
    (fun _ _ => rfl) part.footprint
  intro v hv
  obtain ⟨stored, ⟨w, link⟩, _⟩ := rep.focus (List.mem_append_left _ hv)
  have inc : x.tickets.keys ⊆ out.keys := by rw [(planned_book iss.book plan).2]; exact iss.marks.inc
  exact ⟨rebase_slot stored (u.book.intern_ok p).1 inc iss.stable, w, move_descriptor change hv link⟩

end DCH.Unified.Bootstrap.Functor
