module

public import DCH.Unified.Bootstrap.Functor.CommitSlots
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

open Outer Outer.Catalog
variable {idx : Address} {cell : Cell (epochHeight j)} {e : u.data.frame.Erasure idx cell}
  {site : Site v cell.line (x.dir.tkAddr (u.book.tag cell.line)) x.layout.metadata x.tickets}


def revised (x : Image S j) {ticket} (z : Site v p ticket x.layout.metadata x.tickets) (w : Slot j)
    (rest clean : Rows 12) : Layout j :=
  { peeled x z clean with
    metadata := committed z.meta w
    owned := w.chunkRows ∪ (w.blockRows ∪ rest)
    ranks := changeRanks v w x.layout.ranks }

theorem Selected.revised_before (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    (addr : w.addr = v.addr) (rest clean : Rows 12) :
    (revised x z w rest clean).beforeScan = x.layout.beforeScan := by
  have eq : (changeRanks v w x.layout.ranks).flatten.map Slot.addr =
      x.layout.ranks.flatten.map Slot.addr := by
    rw [change_flatten, List.map_map]
    exact List.map_congr_left (change_addr addr sel.member (slot_routes ok))
  simp [revised, peeled, Layout.beforeScan, eq, ok.shape.free]

theorem Selected.revised_spine (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    (addr : w.addr = v.addr) (rest clean : Rows 12) :
    (revised x z w rest clean).spine = x.layout.beforeScan ++ (shortened x.layout z.cell).reverse := by
  rw [← sel.revised_before ok addr rest clean]
  simp [Layout.beforeScan, Layout.spine, revised, peeled]

theorem Selected.revised_tidy (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    (addr : w.addr = v.addr) (rest clean : Rows 12) : Tidy (revised x z w rest clean) := by
  have tidy := sel.tidy ok clean
  obtain ⟨before, nh⟩ := ok.slot_before sel.member
  have keep (i k : ℕ) (ne : i ≠ w.addr) (blank : BlankFrom z.meta k i) :
      BlankFrom (committed z.meta w) k i := by
    intro r rd
    exact blank r ((commit_other ne).symm.trans rd)
  have dis : w.addr ∉ x.layout.buckets := by
    rw [addr]
    have nd := ok.primary.unique
    simp only [Layout.spine, List.nodup_cons, List.nodup_append] at nd
    exact fun h => nd.2.1.1.2.2 _ h _ (List.mem_map_of_mem sel.member) rfl
  refine ⟨keep _ _ (by rw [addr]; exact nh.symm) tidy.header, ?_, ?_, ?_⟩
  · intro i hi
    exact keep i _ (fun e => dis (e ▸ hi)) (tidy.buckets i hi)
  · intro a ha
    change a ∈ (changeRanks v w x.layout.ranks).flatten at ha
    rw [change_flatten] at ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    change BlankFrom (committed z.meta w) 9 (changeSlot v w y).addr
    rw [change_addr addr sel.member (slot_routes ok) _ hy]
    intro r rd f hf
    obtain ⟨_, lk, _⟩ := (sel.slots ok).focus hy
    obtain ⟨_, row, read, _⟩ := lk
    obtain ⟨_, hit, fields⟩ := commit_keep w read
    obtain rfl := Option.some.inj (rd.symm.trans hit)
    have nine : f = 9 := by omega
    subst f
    exact (fields 9 (by decide) (by decide) (by decide)).trans (tidy.slots y hy _ read 9 le_rfl)
  · intro i hi
    have ne : i ≠ w.addr := by
      rw [addr]; exact fun e => ok.before.2.2 _ before (e ▸ (List.mem_filter.mp hi).1)
    exact keep _ _ ne (tidy.scan i hi)

theorem Selected.commit_path (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    (addr : w.addr = v.addr) :
    ∃ clean, (∃ row, (committed z.meta w).lookup x.layout.header = some row ∧
      row 3 = firstSlot (changeRanks v w x.layout.ranks).flatten ∧ row 4 = .nil ∧
      LivePath12 (ticketDir u.book x.dir.tkAddr) (committed z.meta w) z.cleaned .nil (row 0) (row 1)
        (x.layout.points.filter (· != p)) (shortened x.layout z.cell) clean) ∧ BlankMarks clean := by
  obtain ⟨before, nh⟩ := ok.slot_before sel.member
  obtain ⟨_, rd, active, free, scan⟩ := sel.new_head ok
  have chain := scan.move (m' := committed z.meta w) (fun i hi =>
    commit_other (by rw [addr]; exact fun e => ok.before.2.2 _ before (e ▸ (List.mem_filter.mp hi).1)))
  obtain ⟨clean, path, blank⟩ := (sel.marks ok).realize (sel.book ok)
    (fun _ h => (ok.scan_named (List.mem_filter.mp h).1).2) (sel.survivors ok)
    (ok.primary.nodup.filter _) chain (sel.no_strays ok)
  rw [commit_other (by rw [addr]; exact nh.symm : x.layout.header ≠ w.addr), change_flatten,
    same_first (change_addr addr sel.member (slot_routes ok))]
  exact ⟨_, ⟨_, rd, active, free, path⟩, blank⟩

end DCH.Unified.Bootstrap.Functor
