module

public import DCH.Unified.Bootstrap.Functor.BankSafe
public import DCH.Unified.Bootstrap.Functor.AddVolume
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

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)


variable (book : TicketRep12 x.tickets u.book x.root x.count x.power x.allHead x.dir)
  (rep : PrimaryRep12 J u.data.frame u.book x.dir.tkAddr x.tickets x.prim x.head x.layout)
  (nav : x.navigation u x.tickets)
  (dis : x.tickets.Disjoint x.rest) (blanks : RegistryBlanks x.nav.c x.owned)
  (six : Six x.tickets x.dir u.book.next)

include rep nav six in
theorem marked_tickets : ∀ i w, x.tickets.lookup i = some w → Upper x.data.keys w := by
  have inc : x.owned.keys ⊆ x.data.keys := by
    rw [Image.data, Finmap.keys_union]; exact Finset.subset_union_left
  have sub : x.layout.owned.keys ⊆ x.data.keys ∧ x.layout.metadata.keys ⊆ x.data.keys := by
    rw [← Finset.union_subset_iff, ← Finmap.keys_union, ← rep.heap, Image.data, Finmap.keys_union]
    exact Finset.subset_union_right
  obtain ⟨_, _, _, _, path⟩ := rep.path
  have marks : MarkSet u.book x.dir.tkAddr x.tickets x.layout.points.toFinset
      x.layout.ranks.flatten x.layout.points x.layout.scan := by
    rw [rep.live]; exact rep.marks
  intro i w rd
  apply marked_upper rep.slots marks (old_no_strays path rep.reset) _ sub.1 _ _ rd
    (ticket_pointer nav six inc rd)
  · intro p hp
    exact live_named u (by change p ∈ u.data.frame.epoch.lines; rw [← rep.live]; exact List.mem_toFinset.mpr hp)
  · rw [ids_eq]
    intro i hi
    apply sub.2
    rw [rep.keys]
    exact List.mem_toFinset.mpr (.tail _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_toFinset.mp hi)))))
  · intro i hi
    apply sub.2
    rw [rep.keys]
    exact List.mem_toFinset.mpr (.tail _ (List.mem_append_right _ (List.mem_reverse.mpr
      (List.mem_toFinset.mp hi))))

open FunctorEpoch CostShadow

include book rep dis blanks six in
theorem restore (shape : RankShape x.layout) (tidy : Tidy x.layout)
    (order : x.layout.points = u.data.scan.ret) (apart : x.owned.Disjoint x.prim)
    (ready : Ready u.book x.runImage x.tickets x.dir x.lo x.hi x.lineHead x.lineOrder
      (RecordKeys.Mutable.named u.book.tag u.data.idx))
    {v : TaggedPhase M.toMergerSpec (costHeap D) u.book j} (mirror : Mirror u.data v) :
    Valid J cp u x (x.balance J cp u v) := by
  have hn : x.navigation u x.tickets := ready.nav
  obtain ⟨scrubbed, clean⟩ := scrub_nav book rep hn dis blanks six
  have inc : x.owned.keys ⊆ x.data.keys := by
    rw [Image.data, Finmap.keys_union]; exact Finset.subset_union_left
  exact ⟨dis, apart, book, rep, shape, tidy, order, hn, scrubbed, clean, ready.linked,
    ready.keys, ready.iso, ready.extra, ready.db, ready.bounds, bank_safe book rep hn,
    marked_tickets rep hn six, registry_upper hn blanks inc,
    closed_primary shape tidy rep (Finset.Subset.trans
      (by rw [Image.owned, Finmap.keys_union]; exact Finset.subset_union_left) inc)
      (by rw [Image.data, Finmap.keys_union]; exact Finset.subset_union_right),
    ⟨v, mirror, rfl⟩, blanks, six⟩

end DCH.Unified.Bootstrap.Functor
