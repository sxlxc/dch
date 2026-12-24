module

public import DCH.Unified.Bootstrap.Functor.ErasePrimary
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


theorem erase_hand {heap ts pool trees blocks other nav : Rows 12}
    (eq : heap = m ∪ (ts ∪ (pool ∪ (trees ∪ (blocks ∪ ((other ∪ nav) ∪ f))))))
    (sep : m.Disjoint (ts ∪ (pool ∪ (trees ∪ (blocks ∪ ((other ∪ nav) ∪ f))))))
    (dt : ts.Disjoint (pool ∪ (trees ∪ (blocks ∪ ((other ∪ nav) ∪ f)))))
    (dc : pool.Disjoint (trees ∪ (blocks ∪ ((other ∪ nav) ∪ f))))
    (da : trees.Disjoint (blocks ∪ ((other ∪ nav) ∪ f))) (db : blocks.Disjoint ((other ∪ nav) ∪ f))
    (rf : (other ∪ nav).Disjoint f) (onv : other.Disjoint nav) :
    HandOff heap ts nav pool ((trees ∪ (blocks ∪ other)) ∪ m) f ∧ m.Disjoint (trees ∪ (blocks ∪ other)) := by
  rw [rows_disjoint_union_left] at rf
  simp only [rows_disjoint_union_right] at sep dt dc da db
  obtain ⟨mt, mc, ma, mb, ⟨mo, mn⟩, mf⟩ := sep
  obtain ⟨tc, ta, tb, ⟨to_, tn⟩, tf⟩ := dt
  obtain ⟨ca, cb, ⟨co, cn⟩, cf⟩ := dc
  refine ⟨⟨?_, ?_, tn, ?_, ?_⟩, by simp only [rows_disjoint_union_right]; exact ⟨ma, mb, mo⟩⟩
  · simp only [eq, rows_union_assoc]
    rw [swap_left mt, swap_left mc, swap_left ma, swap_left mb, swap_left mo, swap_left mn,
      swap_left onv, swap_left db.1.2, swap_left da.2.1.2, swap_left cn]
  · rw [rows_disjoint_union_left]
    simp only [rows_disjoint_union_right]
    exact ⟨⟨tc, ⟨⟨ta, tb, to_⟩, rows_disjoint_comm mt⟩, tf⟩,
      rows_disjoint_comm cn, ⟨⟨rows_disjoint_comm da.2.1.2, rows_disjoint_comm db.1.2, rows_disjoint_comm onv⟩,
        rows_disjoint_comm mn⟩, rf.2⟩
  · simp only [rows_disjoint_union_right]; exact ⟨⟨⟨ca, cb, co⟩, rows_disjoint_comm mc⟩, cf⟩
  · simp only [rows_disjoint_union_left]; exact ⟨⟨da.2.2, db.2, rf.1⟩, mf⟩

structure EraseInput (s : CatalogStore J) (x : Image S j) (f : Rows 12) : Prop where
  heap : s.heap = x.layout.metadata ∪ (x.tickets ∪ (x.layout.owned ∪ (x.rest ∪ f)))
  sep : x.layout.metadata.Disjoint (x.tickets ∪ (x.layout.owned ∪ (x.rest ∪ f)))
  tickets : x.tickets.Disjoint (x.layout.owned ∪ (x.rest ∪ f))
  primary : x.layout.owned.Disjoint (x.rest ∪ f)
  frame : x.rest.Disjoint f

theorem erase_input (ok : Valid J cp u x amount) {s : Mem J S}
    (heap : s.heap = x.data ∪ f) (dis : x.data.Disjoint f) :
    EraseInput (callStore s (eraseSrc J S)) x f := by
  obtain ⟨d, pf⟩ := rows_disjoint_union_left.mp dis
  obtain ⟨tf, rf⟩ := rows_disjoint_union_left.mp d
  obtain ⟨tp, rp⟩ := rows_disjoint_union_left.mp ok.apart
  rw [ok.primary.heap] at tp rp pf
  obtain ⟨ofr, mf⟩ := rows_disjoint_union_left.mp pf
  obtain ⟨to_, tm⟩ := rows_disjoint_union_right.mp tp
  obtain ⟨ro, rm⟩ := rows_disjoint_union_right.mp rp
  refine ⟨?_, ?_, ?_, rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ro, ofr⟩, rf⟩
  · change s.heap = _
    simp only [heap, Image.data, Image.owned, ok.primary.heap, rows_union_assoc]
    rw [swap_left ro, swap_left rm, swap_left ok.primary.separate, swap_left tm]
  · simp only [rows_disjoint_union_right]
    exact ⟨rows_disjoint_comm tm, rows_disjoint_comm ok.primary.separate, rows_disjoint_comm rm, mf⟩
  · simp only [rows_disjoint_union_right]
    exact ⟨to_, ok.separate, tf⟩

end DCH.Unified.Bootstrap.Functor
