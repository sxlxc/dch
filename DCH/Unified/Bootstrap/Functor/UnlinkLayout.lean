module

public import DCH.Unified.Bootstrap.Functor.UnlinkSpine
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


open JoinDelete.Physical (Directory)
variable {v w : Slot j} {p q : Point} {i k : ℕ} {r : Fin 12 → Word} {m rest f : Rows 12}
  {z : Site v p (x.dir.tkAddr (u.book.tag p)) x.layout.metadata x.tickets}


def peeled (x : Image S j) {ticket}
    (z : Site v p ticket x.layout.metadata x.tickets) (clean : Rows 12) : Layout j :=
  { x.layout with
    metadata := z.meta, free := [], scan := shortened x.layout z.cell,
    points := x.layout.points.filter (· != p), clean := clean }

theorem Valid.slot_before (ok : Valid J cp u x amount) (mem : w ∈ x.layout.ranks.flatten) :
    w.addr ∈ x.layout.beforeScan ∧ w.addr ≠ x.layout.header := by
  have hit : w.addr ∈ x.layout.beforeScan.tail :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  exact ⟨List.mem_of_mem_tail hit, fun e => (List.nodup_cons.mp ok.before.1).1 (e ▸ hit)⟩

theorem Valid.bucket_before (ok : Valid J cp u x amount) (mem : i ∈ x.layout.buckets) :
    i ∈ x.layout.beforeScan ∧ i ≠ x.layout.header := by
  have hit : i ∈ x.layout.beforeScan.tail := List.mem_append_left _ (List.mem_append_left _ mem)
  exact ⟨List.mem_of_mem_tail hit, fun e => (List.nodup_cons.mp ok.before.1).1 (e ▸ hit)⟩

theorem Selected.kept (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    LinksKept x.layout.metadata z.meta x.layout.ranks.flatten := by
  intro a ha row read
  obtain ⟨before, nh⟩ := ok.slot_before ha
  obtain ⟨ne, left, _⟩ := sel.away ok before
  obtain ⟨w', rd, change⟩ := sel.rows ne read
  refine ⟨_, rd, ?_⟩
  intro f nf
  by_cases hi : 3 ≤ f.val
  · exact change.upper f hi
  have low : f = 0 ∨ f = 1 := by omega
  rcases low with rfl | rfl
  · simp [change.head, nh]
  · simp [change.forward, nh, left]

theorem Selected.levels (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    Levels z.meta 0 x.layout.ranks x.layout.buckets := by
  refine (levels_zero ok.primary.table ok.primary.fit).copy (sel.kept ok) ?_
  intro a ha row read
  obtain ⟨before, nh⟩ := ok.bucket_before ha
  obtain ⟨ne, left, _⟩ := sel.away ok before
  obtain ⟨_, rd, change⟩ := sel.rows ne read
  exact ⟨_, rd, by simp [change.head, nh], by simp [change.forward, nh, left]⟩

theorem Selected.slots (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    Slots12 J u.book x.dir.tkAddr z.cleaned.keys z.meta x.layout.ranks.flatten x.layout.owned := by
  rw [sel.keys.2]
  exact relocate_slots ok.primary.slots (sel.kept ok)

theorem Selected.blank (sel : Selected u x p v z)
    (lo : 3 ≤ k) (ne : i ≠ z.cell) (blank : BlankFrom x.layout.metadata k i) :
    BlankFrom z.meta k i := by
  intro w rd f hf
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  rw [sel.keys.1] at mem
  obtain ⟨old, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (Finset.mem_erase.mp mem).2)
  obtain ⟨row, hit, eff⟩ := sel.rows ne read
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  exact (eff.upper _ (lo.trans hf)).trans (blank _ read _ hf)

theorem Selected.tidy (sel : Selected u x p v z) (ok : Valid J cp u x amount) (clean : Rows 12) :
    Tidy (peeled x z clean) := by
  refine ⟨sel.blank (by decide) (sel.away ok List.mem_cons_self).1 ok.tidy.header, ?_, ?_, ?_⟩
  · intro a ha
    exact sel.blank le_rfl (sel.away ok (ok.bucket_before ha).1).1 (ok.tidy.buckets a ha)
  · intro a ha
    exact sel.blank (by decide) (sel.away ok (ok.slot_before ha).1).1 (ok.tidy.slots a ha)
  · intro a ha
    obtain ⟨old, ne⟩ := List.mem_filter.mp ha
    exact sel.blank le_rfl (bne_iff_ne.mp ne) (ok.tidy.scan _ old)

theorem peeled_spine (ok : Valid J cp u x amount) (clean : Rows 12) :
    (peeled x z clean).spine = x.layout.beforeScan ++ (shortened x.layout z.cell).reverse := by
  simp [peeled, Layout.spine, Layout.beforeScan, ok.shape.free]

end DCH.Unified.Bootstrap.Functor
