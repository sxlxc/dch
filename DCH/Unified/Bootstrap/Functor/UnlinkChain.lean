module

public import DCH.Unified.Bootstrap.Functor.UnlinkRows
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


structure Selected (u : Phase M hp j) (x : Image S j) (p : Point) (v : Slot j)
    (z : Site v p (x.dir.tkAddr (u.book.tag p)) x.layout.metadata x.tickets) : Prop where
  header : z.header = x.layout.header
  anchor : z.anchor = x.layout.anchor
  pair : (p, z.cell) ∈ x.layout.points.zip x.layout.scan
  member : v ∈ x.layout.ranks.flatten
  live : p ∈ v.live

theorem Valid.select (ok : Valid J cp u x amount) (live : p ∈ u.data.live) :
    ∃ v : Slot j, ∃ z : Site v p (x.dir.tkAddr (u.book.tag p)) x.layout.metadata x.tickets,
      Selected u x p v z := by
  have known := live_named u live
  obtain ⟨v, hv, z, head, anchor, _, inSlot, _⟩ := ok.primary.eraseSite known live
  obtain ⟨base, read, marked⟩ := ok.primary.marks p known
  obtain rfl := Option.some.inj (read.symm.trans z.ticketRead)
  rw [ite_eq_left live] at marked
  obtain ⟨_, _, _, _, _, i, pair, ptr⟩ := marked
  obtain rfl := Word.ptr.inj (ptr.symm.trans z.scan)
  exact ⟨_, _, head, anchor, pair, hv, inSlot⟩

theorem Selected.mem (sel : Selected u x p v z) : z.cell ∈ x.layout.scan :=
  (List.of_mem_zip sel.pair).2

theorem Valid.before (ok : Valid J cp u x amount) :
    x.layout.beforeScan.Nodup ∧ x.layout.anchor ∈ x.layout.beforeScan ∧
    ∀ i ∈ x.layout.beforeScan, i ∉ x.layout.scan := by
  have nd := ok.primary.unique
  rw [show x.layout.spine = x.layout.beforeScan ++ x.layout.scan.reverse by
    simp [Layout.spine, Layout.beforeScan]] at nd
  exact ⟨(List.nodup_append.mp nd).1, List.getLast_mem _,
    fun i hi h => (List.nodup_append.mp nd).2.2 i hi i (List.mem_reverse.mpr h) rfl⟩

def shortened (l : Layout j) (i : ℕ) := l.scan.filter (· != i)

theorem Selected.rows (sel : Selected u x p v z) (ne : i ≠ z.cell)
    (rd : x.layout.metadata.lookup i = some r) :
    ∃ w, z.meta.lookup i = some w ∧
      RemovedRow x.layout.header x.layout.anchor i (z.row 2) (z.row 1) r w := by
  rw [← sel.header, ← sel.anchor]
  exact read_unlinked rd ne z.before z.after

theorem Selected.chain (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    (h : x.layout.metadata.lookup x.layout.header = some r) :
    (z.row 2 = .nil ∨ OnChain x.layout.scan (z.row 2)) ∧
    (z.row 1 = .nil ∨ OnChain x.layout.scan (z.row 1)) ∧
    ScanChain (ticketDir u.book x.dir.tkAddr) z.meta .nil
      (if z.row 2 = .nil then z.row 1 else r 0) (if z.row 1 = .nil then z.row 2 else r 1)
      (x.layout.points.filter (· != p)) (shortened x.layout z.cell) := by
  obtain ⟨header, read, _, _, path⟩ := ok.primary.path
  obtain rfl := Option.some.inj (h.symm.trans read)
  refine (scan_chain path).cut ok.old_scan.1 (by simp [OnChain]) ok.primary.nodup sel.pair z.read ?_
  intro a ha ne w rd
  obtain ⟨w', lookup, change⟩ := sel.rows ne rd
  have nh := (ok.old_scan.2 a ha).1
  have na : a ≠ x.layout.anchor := fun e => ok.before.2.2 _ ok.before.2.1 (e ▸ ha)
  exact ⟨_, lookup, by simp [change.head, nh], by simp [change.forward, nh], by simp [change.back, na]⟩

theorem Selected.away (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    (mem : i ∈ x.layout.beforeScan) :
    i ≠ z.cell ∧ z.row 2 ≠ .ptr i ∧ z.row 1 ≠ .ptr i := by
  have dis := ok.before.2.2 _ mem
  obtain ⟨_, rd, _⟩ := ok.primary.path
  obtain ⟨prev, next, _⟩ := sel.chain ok rd
  have ne (w : Word) (h : w = .nil ∨ OnChain x.layout.scan w) : w ≠ .ptr i := by
    rintro rfl
    obtain ⟨k, mem, ptr⟩ := h.resolve_left (by simp)
    exact dis ((Word.ptr.inj ptr).symm ▸ mem)
  exact ⟨fun e => dis (e.symm ▸ sel.mem), ne _ prev, ne _ next⟩

end DCH.Unified.Bootstrap.Functor
