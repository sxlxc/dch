module

public import DCH.Unified.Bootstrap.Functor.CarryState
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


variable {kept : Rows 12}

theorem CarryState.oldRows (st : CarryState a site pre todo used todoIds q m)
    (ok : Valid J cp u x amount) (loc : Located u x p dir site)
    {i : ℕ} (hi : i ∈ region x.layout a.v todo) :
    m.lookup i = (bookRows a.v site).lookup i ∧ i ∉ controls x.layout := by
  have z := ok.zones (seed_reservation a site)
  have dis := (z.split (pre := pre.flatten) (vs := []) (ws := (targetGroups x.layout todo).flatten)
    (by rw [st.ranks, List.flatten_append, List.nil_append])).2
  have miss := Finset.disjoint_left.mp dis hi
  have out : i ∉ used := by
    intro mem
    obtain ⟨ys, eq, _⟩ := loc.buckets ok
    apply miss
    rw [controls, eq, st.idsEq]
    exact List.mem_toFinset.mpr (.tail _ (List.mem_append_left _ (List.mem_append_left _ mem)))
  rw [st.rows i (by rw [st.keys]; exact Finset.mem_union_left _ hi), clearedAt, ite_eq_right out]
  exact ⟨rfl, miss⟩

theorem CarryState.keep (st : CarryState a site pre todo used todoIds q m)
    (ok : Valid J cp u x amount) (keys : kept.keys = region x.layout a.v todo) (out : Rows 12) :
    KeepMarks x out a.handle (scratchAddr J a.v) (cellAddr J a.v)
      ((out ∪ keptRows (pieces (targetGroups x.layout todo).flatten) kept x.rest).keys ∪ q.handles) := by
  rw [keptRows, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union, keys, st.handles]
  have tail := handle_in (st.slots ok)
  have all : x.layout.ranks.flatten.map Slot.operand =
      (pre.flatten ++ (targetGroups x.layout todo).flatten).map Slot.operand := by
    rw [st.ranks, List.flatten_append]
  have sub : (ids (pending x.layout.ranks).flatten).toFinset ⊆
      (ids (targetGroups x.layout todo).flatten).toFinset := by
    rw [ids_eq, ids_eq, targetGroups, List.flatten_append, List.map_append, List.toFinset_append]
    exact Finset.subset_union_right
  unfold KeepMarks
  rw [all, handle_append]
  simp only [region, suffixKeys, stationary, Finset.subset_iff, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at tail sub ⊢
  grind

theorem CarryState.closed (st : CarryState a site pre todo used todoIds q m)
    (ok : Valid J cp u x amount) (iss : Issued J u x p ts dir t)
    (loc : Located u x p dir site) (plan : Planned J a site out)
    (keys : kept.keys = region x.layout a.v todo)
    (same : ∀ i ∈ kept.keys, kept.lookup i = m.lookup i) :
    let other := keptRows (pieces (targetGroups x.layout todo).flatten) kept x.rest
    Closed10 ((out ∪ other).keys ∪ q.handles) (out ∪ other) := by
  let A := pieces (targetGroups x.layout todo).flatten
  let T := (out ∪ keptRows A kept x.rest).keys ∪ q.handles
  have sub : out.keys ∪ (A.keys ∪ (kept.keys ∪ x.rest.keys)) ⊆ T := by
    simp only [T, keptRows, Finmap.keys_union]; exact Finset.subset_union_left
  simp only [Finset.union_subset_iff] at sub
  have tkIn : ts.keys ⊆ T := (planned_book iss.book plan).2 ▸ sub.1
  have cl := iss.carry_marks ok loc plan (st.keep ok keys out)
  have sep := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp
    (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp a.tickets).2).2).2).2
  have apart : out.Disjoint x.rest := by
    rw [rows_disjoint_iff_keys, (planned_book iss.book plan).2, ← rows_disjoint_iff_keys]
    exact (rows_disjoint_union_right.mp sep).1
  refine closed10_union (fun i r rd => cl i r
    (by rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd])) (closed10_union
      (slots_closed (st.slots ok) (iss.marks.inc.trans tkIn) sub.2.1)
      (closed10_union ?_ (fun i r rd => cl i r (at_right apart rd))))
  intro i row rd
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  have hi := keys ▸ mem
  rw [same i mem, (st.oldRows ok loc hi).1] at rd
  exact (seed_reservation a site).safe ok loc iss st.ranks tkIn sub.2.1
    (by rw [keys] at sub; exact sub.2.2.1) hi rd

end DCH.Unified.Bootstrap.Functor
