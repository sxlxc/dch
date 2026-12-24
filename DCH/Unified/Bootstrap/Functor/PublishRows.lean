module

public import DCH.Unified.Bootstrap.Functor.SlotWrites
import all DCH.Unified.Bootstrap.PrimaryCatalog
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

variable {e : u.data.frame.Addition p} {v : Slot j} {y : AddStore J}
  {part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a}


def entryImage (a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
    (x.layout.owned ∪ (x.rest ∪ f)) s) (site : AddSite x.layout.metadata ts (newAddr u dir p))
    (part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a) (v : Slot j) :=
  slotImage (.ptr v.root) v.rb (if part.target.active = .nil then part.target.target.hdr 1 else part.target.active)
    v.first v.last (.scalar v.weight) (.scalar site.ids.length) part.target.active (part.target.target.bucket 0)

def publishedRows (m : Rows 12)
    (part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a) (v : Slot j) :=
  slotHeap m site.header site.stop site.last (scratchAddr J a.v)
    (entryImage a site part v) (.scalar site.size)

theorem FinalCarry.rows (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (v : Slot j) :
    part.target.rows v = publishedRows m part v ∪ pendingRows x.layout ∧
    (publishedRows m part v).Disjoint (pendingRows x.layout) ∧
    (publishedRows m part v).keys = m.keys := by
  obtain ⟨_, _, _, ⟨target⟩⟩ := final.state.destination ok loc
  have sep : m.Disjoint (pendingRows x.layout) :=
    rows_disjoint_comm (rows_disjoint_union_right.mp final.state.apart.slots).1
  change slotHeap part.target.residual site.header site.stop site.last (scratchAddr J a.v)
    (entryImage a site part v) (.scalar site.size) = _ ∧ _
  rw [final.residual]
  exact slotHeapFrame target sep _ _

theorem Located.control (loc : Located u x p dir site) (ok : Valid J cp u x amount) :
    site.stop ∈ x.layout.buckets ∧ site.last ∈ x.layout.buckets ∧
    site.header ∉ x.layout.buckets ∧ site.header ∉ site.ids ∧ site.stop ∉ site.ids ∧
    x.layout.buckets.Nodup ∧ Arena.front x.layout.buckets.reverse .nil = .ptr site.last := by
  obtain ⟨ys, split, _⟩ := loc.buckets ok
  have nd := ok.primary.unique
  simp only [Layout.spine, List.append_assoc, List.nodup_cons, List.nodup_append] at nd
  have outside : site.header ∉ x.layout.buckets :=
    fun h => nd.1 (List.mem_append_left _ (loc.header ▸ h))
  have last := loc.last
  rw [Image.last, split, List.reverse_append, Arena.front, List.head?_append,
    List.head?_reverse, List.getLast?_eq_some_getLast (by simp)] at last
  have eq : Arena.front x.layout.buckets.reverse .nil = .ptr site.last := by
    rw [split, List.reverse_append, Arena.front, List.head?_append,
      List.head?_reverse, List.getLast?_eq_some_getLast (by simp)]
    exact last
  have distinct := nd.2.1
  rw [split] at distinct
  exact ⟨split.symm ▸ List.mem_append_right _ List.mem_cons_self, List.mem_reverse.mp
    (Arena.front_mem eq.symm), outside, fun h => outside (split.symm ▸ List.mem_append_left _ h),
    fun h => (List.nodup_append.mp distinct).2.2 _ h _ List.mem_cons_self rfl, nd.2.1, eq⟩

theorem FinalCarry.read_control (final : FinalCarry a site e part m) {i}
    (mem : i ∈ controls x.layout) :
    m.lookup i = clearedAt (bookRows a.v site) site.ids i :=
  final.state.rows _ (by rw [final.state.keys]; exact Finset.mem_union_right _ mem)

theorem FinalCarry.tail (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) {i} (mem : i ∈ region x.layout a.v [])
    (ne : i ≠ scratchAddr J a.v) (v : Slot j) :
    (publishedRows m part v).lookup i = (bookRows a.v site).lookup i := by
  obtain ⟨rd, miss⟩ := final.state.oldRows ok loc mem
  obtain ⟨stop, last, _⟩ := loc.control ok
  have out : i ∉ x.layout.buckets := fun h => miss (List.mem_toFinset.mpr (.tail _ h))
  have hd : i ≠ site.header := fun h => miss (by simp [controls, h, loc.header])
  rw [publishedRows, write_other hd (fun e => out (e.symm ▸ stop)) (fun e => out (e.symm ▸ last)) ne, rd]

theorem FinalCarry.entry (final : FinalCarry a site e part m) (v : Slot j) :
    (publishedRows m part v).lookup (scratchAddr J a.v) = some (entryImage a site part v) := by
  have hd : site.header ≠ scratchAddr J a.v := part.target.target.hd
  have sd : site.stop ≠ scratchAddr J a.v := part.target.target.id
  have ld : site.last ≠ scratchAddr J a.v := part.target.distinct
  have _ := final.active
  exact write_dest hd sd ld

end DCH.Unified.Bootstrap.Functor
