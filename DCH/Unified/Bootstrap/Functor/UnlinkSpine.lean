module

public import DCH.Unified.Bootstrap.Functor.UnlinkChain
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


theorem Span.last {xs : List ℕ} {w : Word} (h : Span m w xs) (ne : xs ≠ [])
    (rd : m.lookup (xs.getLast ne) = some r) : r 2 = w := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    cases xs with
    | nil =>
      obtain ⟨s, read, link⟩ := h.1
      obtain rfl := Option.some.inj (rd.symm.trans read)
      exact link
    | cons => exact ih h.2 (by simp) rd

theorem Selected.new_head (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    ∃ w, z.meta.lookup x.layout.header = some w ∧
      w 3 = firstSlot x.layout.ranks.flatten ∧ w 4 = .nil ∧
      ScanChain (ticketDir u.book x.dir.tkAddr) z.meta .nil (w 0) (w 1)
        (x.layout.points.filter (· != p)) (shortened x.layout z.cell) := by
  obtain ⟨r, rd, first, free, _⟩ := ok.primary.path
  obtain ⟨ne, left, _⟩ := sel.away ok (i := x.layout.header) List.mem_cons_self
  obtain ⟨w, read, effect⟩ := sel.rows ne rd
  rw [ok.shape.free] at free
  refine ⟨_, read, (effect.upper 3 (by decide)).trans first, (effect.upper 4 (by decide)).trans free, ?_⟩
  simp only [effect.head, effect.forward, and_true, ite_eq_right left]
  exact (sel.chain ok rd).2.2

theorem Selected.spine (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    Arena.SpineAt 2 z.meta (x.layout.beforeScan ++ (shortened x.layout z.cell).reverse) := by
  obtain ⟨r, rd, _, _, live⟩ := ok.primary.path
  obtain ⟨_, _, path⟩ := sel.chain ok rd
  have old := span_nil.mpr ok.primary.spine
  rw [show x.layout.spine = x.layout.beforeScan ++ x.layout.scan.reverse by
    simp [Layout.spine, Layout.beforeScan], span_append] at old
  rw [← span_nil, span_append]
  refine ⟨old.1.patch ok.before.1 (anchor_eq _).symm ?_, path.reverse⟩
  intro i hi row read
  obtain ⟨ne, _, right⟩ := sel.away ok hi
  obtain ⟨_, hit, change⟩ := sel.rows ne read
  refine ⟨_, hit, ?_⟩
  rw [change.back, ← path.info.2.1]
  by_cases eq : i = x.layout.anchor
  · subst i
    have last : row 2 = r 1 :=
      (old.1.last (by simp [Layout.beforeScan]) read).trans (scan_chain live).info.2.1.symm
    simp [right, last]
  · simp [eq, right]

theorem Selected.keys (sel : Selected u x p v z) :
    z.meta.keys = x.layout.metadata.keys.erase z.cell ∧ z.cleaned.keys = x.tickets.keys := by
  have key := Finmap.mem_of_lookup_eq_some z.ticketRead
  refine ⟨?_, by rw [Site.cleaned, PolyNavAlloc.rows_keys_insert, Finset.insert_eq_of_mem key]⟩
  have _ := sel.mem
  unfold Site.meta unlinked
  rw [Finmap.keys_erase]
  have hd := z.headLive
  have anc := z.anchorLive
  have before := z.before
  have after_ := z.after
  generalize z.row 2 = prev at before ⊢
  generalize z.row 1 = next at after_ ⊢
  rcases before with rfl | ⟨a, ha, rfl⟩ <;> rcases after_ with rfl | ⟨b, hb, rfl⟩ <;>
    simp only [backRows, updateNeighbor, ite_true, reduceCtorEq, ite_false] <;>
    repeat rw [putField_keys (by repeat first | assumption | apply putField_mem)]

theorem Selected.unique (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    (x.layout.beforeScan ++ (shortened x.layout z.cell).reverse).Nodup ∧
    z.meta.keys = (x.layout.beforeScan ++ (shortened x.layout z.cell).reverse).toFinset := by
  refine ⟨List.nodup_append.mpr ⟨ok.before.1, List.nodup_reverse.mpr (ok.old_scan.1.filter _), ?_⟩, ?_⟩
  · intro i hi k hk eq
    subst k
    exact ok.before.2.2 _ hi (List.mem_filter.mp (List.mem_reverse.mp hk)).1
  · rw [sel.keys.1, ok.primary.keys, show x.layout.spine = x.layout.beforeScan ++ x.layout.scan.reverse by
      simp [Layout.spine, Layout.beforeScan]]
    ext i
    have ne : i ∈ x.layout.beforeScan → i ≠ z.cell := fun h => (sel.away ok h).1
    simp only [Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_reverse,
      shortened, List.mem_filter, bne_iff_ne]
    tauto

end DCH.Unified.Bootstrap.Functor
