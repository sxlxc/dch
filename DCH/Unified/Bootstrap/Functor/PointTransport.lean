module

public import DCH.Unified.Bootstrap.Functor.TicketOps
public import DCH.Parametric.RecordRebase
import Mathlib.Tactic

/-! Transport the ticket observations used by crossing keys. A red-black
tree node cannot serve as a point, since its fourth field is a child
link. Thus dictionary rotations preserve all existing point reads. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps

def PointsKept (a b : Rows 12) := ∀ i r, PointAt12 a i r → PointAt12 b i r

theorem child_link {h : Rows 4} {t : Columns.TreeMachine.Tree}
    (stored : Columns.TreeMachine.Stored h t) {i : ℕ} (mem : i ∈ Columns.TreeMachine.names t) :
    ∃ row, h.lookup i = some row ∧ ∀ x, row 3 ≠ .scalar x := by
  induction stored with
  | nil => simp [Columns.TreeMachine.names] at mem
  | @node c l v r read _ _ il ir =>
    rw [Columns.TreeMachine.names, Finset.mem_insert, Finset.mem_union] at mem
    rcases mem with rfl | left | right
    · refine ⟨_, read, ?_⟩
      change ∀ x, Columns.TreeMachine.root r ≠ .scalar x
      cases r <;> simp [Columns.TreeMachine.root]
    · exact il left
    · exact ir right

theorem point_id {ts b rt count pow hd state} (book : TicketRep12 ts b rt count pow hd state)
    {i r} (pt : PointAt12 ts i r) : i ∈ state.d.ids := by
  obtain ⟨w, rd, _, _, val⟩ := pt
  have mem : i ∈ ts.keys := Finmap.mem_of_lookup_eq_some rd
  rw [book.keysEqArea, TicketTree.Directory.area, Finset.mem_union] at mem
  rcases mem with id | node
  · exact id
  · obtain ⟨row, read, child⟩ := child_link book.ttAt.index.stored node
    rw [Arena.project_lookup, Barrier.projectN_lookup, rd] at read
    obtain rfl := Option.some.inj read
    exact (child _ val).elim

theorem Issued.points {p : Point} {ts : Rows 12} {dir : TicketState} {t : Mem J S}
    (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount) : PointsKept x.tickets ts :=
  fun i _ pt => pt.mono (iss.ids i (point_id ok.book pt)).symm

theorem points_extra {ts ts' : Rows 12} (same : SameTicketFields ts ts') : PointsKept ts ts' := by
  rintro i r ⟨w, rd, x, y, z⟩
  obtain ⟨v, read, eq⟩ := same i w rd
  exact ⟨v, read, (eq 0 (by decide) (by decide) (by decide)).trans x,
    (eq 1 (by decide) (by decide) (by decide)).trans y,
    (eq 3 (by decide) (by decide) (by decide)).trans z⟩

theorem named_extension (u : Phase M hp j) {b} (ext : u.book.Extends b) :
    RecordKeys.Mutable.named b.tag u.data.idx = RecordKeys.Mutable.named u.book.tag u.data.idx :=
  RecordKeys.Mutable.support_eq (RecordCatalog.scope u.data).2 ext.tag

theorem move_key {tickets tickets' pg : Rows 12} {addr k}
    (hk : KeyOwned12 tickets pg addr k) (htk : PointsKept tickets tickets') :
    KeyOwned12 tickets' pg addr k := by
  obtain ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, hrest⟩ := hk
  refine ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, ?_⟩
  cases k with
  | zero | bottom | top => exact hrest
  | crossing a b _ =>
    obtain ⟨pa, pb, r1, r2, ra, rb⟩ := hrest
    exact ⟨pa, pb, r1, r2, htk _ _ ra, htk _ _ rb⟩

theorem move_page {α} {childAddr : α → ℕ} {tickets tickets' pg p root S}
    (ht : PageTree childAddr tickets pg p root S)
    (htk : PointsKept tickets tickets') :
    PageTree childAddr tickets' pg p root S := by
  induction ht with
  | tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi h1' h2' h3' =>
    exact .tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (move_key hlo htk) (move_key hhi htk) h1' h2' h3'
  | fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb _ _ hdisLR hc5 hdisTop il ir =>
    exact .fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (move_key hlo htk) (move_key hhi htk)
      (move_key ha htk) (move_key hb htk)
      il ir hdisLR hc5 hdisTop

end DCH.Unified.Bootstrap.Functor
