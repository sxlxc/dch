module

public import DCH.Unified.Bootstrap.Functor.PrimaryClosed
public import DCH.Unified.Bootstrap.Functor.Dispatch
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



structure HandOff (heap ts rest pool prim f : Rows 12) : Prop where
  heapEq : heap = (ts ∪ rest) ∪ (pool ∪ (prim ∪ f))
  dis : (ts ∪ rest).Disjoint (pool ∪ (prim ∪ f))
  separate : ts.Disjoint rest
  poolDis : pool.Disjoint (prim ∪ f)
  frame : prim.Disjoint f

theorem hand_off {heap rows trees blocks m rest : Rows 12}
    (split : m.Disjoint rows)
    (eq : heap = (m ∪ rows) ∪ (ts ∪ (c ∪ (trees ∪ (blocks ∪ (rest ∪ f))))))
    (sep : (m ∪ rows).Disjoint (ts ∪ (c ∪ (trees ∪ (blocks ∪ (rest ∪ f))))))
    (d : ts.Disjoint (c ∪ (trees ∪ (blocks ∪ (rest ∪ f)))))
    (dc : c.Disjoint (trees ∪ (blocks ∪ (rest ∪ f))))
    (dt : trees.Disjoint (blocks ∪ (rest ∪ f))) (db : blocks.Disjoint (rest ∪ f))
    (rf : rest.Disjoint f) :
    HandOff heap ts rest c ((trees ∪ (blocks ∪ rows)) ∪ m) f := by
  have outer := (rows_disjoint_union_right.mp sep).1
  have inner := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp sep).2).1
  rw [rows_disjoint_union_left] at sep
  simp only [rows_disjoint_union_right] at sep d dc dt db
  obtain ⟨⟨mt, mc, ma, mb, mr, mf⟩, rt, rc, ra, rb, rr, rf'⟩ := sep
  refine ⟨?_, ?_, d.2.2.2.1, ?_, ?_⟩
  · rw [eq, swap_left outer, swap_left inner]
    simp only [rows_union_assoc]
    rw [swap_left db.1, swap_left dt.2.1, swap_left rr, swap_left mr,
      swap_left ra, swap_left ma, swap_left rb, swap_left mb, swap_left split, swap_left dc.2.2.1]
  · simp only [rows_disjoint_union_left]
    simp only [rows_disjoint_union_right]
    exact ⟨⟨d.1, ⟨⟨d.2.1, d.2.2.1, rows_disjoint_comm rt⟩, rows_disjoint_comm mt⟩, d.2.2.2.2⟩,
      rows_disjoint_comm dc.2.2.1, ⟨⟨rows_disjoint_comm dt.2.1, rows_disjoint_comm db.1,
        rows_disjoint_comm rr⟩, rows_disjoint_comm mr⟩, rf⟩
  · simp only [rows_disjoint_union_right]
    exact ⟨⟨⟨dc.1, dc.2.1, rows_disjoint_comm rc⟩, rows_disjoint_comm mc⟩, dc.2.2.2⟩
  · simp only [rows_disjoint_union_left]
    exact ⟨⟨dt.2.2, db.2, rf'⟩, mf⟩

theorem FinalCarry.heap (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs) (clean : Rows 12) :
    HandOff y.heap part.markedRows x.rest c (primaryRows (posted m part v clean)) f := by
  obtain ⟨eq, sep, _⟩ := final.rows ok loc v
  have heap := ins.heap
  have dis := ins.sep
  rw [eq] at heap dis
  exact hand_off sep heap dis ins.tickets ins.journal ins.trees ins.block final.state.apart.restDis

end DCH.Unified.Bootstrap.Functor
