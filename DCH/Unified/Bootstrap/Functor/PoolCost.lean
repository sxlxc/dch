module

public import DCH.Unified.Bootstrap.Functor.Commit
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

open FunctorEpoch CostShadow

variable {ts ts' pool f : Rows 12} {dir : TicketState} {p : Point} {s t : Mem J S}
  {l : Layout j} {desk : EditStore} {cs : List SCall} {u' : Phase M hp j}
variable {a d : RunImage S} {v w : Mem J S} {q : Job S j}

def primaryRate (J : PhysJoinDelete M) :=
  2 * AddRegs J + 2 * CatalogRegs J + 8 + addRate J + eraseRate J

def scale (J : PhysJoinDelete M) := 5 * primaryRate J

def extraRate (S : PhysSecondary hp X) :=
  ticketInternRate + ticketLookupRate + 2 * RunRegs S + 190

def price (M : PhysMerger) (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  localRate S (scale J) (extraRate S) (Tagged.factor M.toMergerSpec hp.toVerticalHeap)
    (Tagged.factor M.toMergerSpec (costHeap D))

def Image.reserve (x : Image S j) (J : PhysJoinDelete M) :=
  primaryCredit (rankCapacity j + 1) (x.layout.bank J) x.prim

theorem ticket_frame (ok : Valid J cp u x amount)
    (heap : s.heap = x.data ∪ f) (dis : x.data.Disjoint f) :
    s.heap = x.tickets ∪ (x.rest ∪ (x.prim ∪ f)) ∧
    x.tickets.Disjoint (x.rest ∪ (x.prim ∪ f)) ∧ x.rest.Disjoint f ∧ x.prim.Disjoint f := by
  rw [Image.data, Image.owned, rows_union_assoc, rows_union_assoc] at heap
  rw [Image.data, Image.owned, rows_disjoint_union_left, rows_disjoint_union_left] at dis
  exact ⟨heap, rows_disjoint_union_right.mpr ⟨ok.separate, rows_disjoint_union_right.mpr
    ⟨(rows_disjoint_union_left.mp ok.apart).1, dis.1.1⟩⟩, dis.1.2, dis.2⟩

variable {P : Code J S} {work peak budget extra : ℕ} {y : Image S j}

theorem CatalogPost.pool_cost (post : CatalogPost t v x u' dir ts ts' pool f l desk cs)
    (start : t.heap = ts ∪ (x.rest ∪ (x.prim ∪ f)))
    (sep : ts.Disjoint (x.rest ∪ (x.prim ∪ f)))
    (rf : x.rest.Disjoint f) (pf : x.prim.Disjoint f) (apart : x.owned.Disjoint x.prim)
    (run : P.Runs t v work peak)
    (pay : work + l.bank J ≤ x.layout.bank J + primaryRate J * budget)
    (out : y.prim = primaryRows l) (bank : y.layout.bank J = l.bank J) (extra : ℕ) :
    work + 4 * pool.keys.card + y.reserve J ≤ x.reserve J + scale J * (extra + budget) := by
  have floor : rankCapacity j + 1 ≤ (primaryRows l).keys.card := by
    rw [post.rep.heap, rows_union_card post.rep.separate, post.rep.keys,
      List.toFinset_card_of_nodup post.rep.unique]
    simp only [Layout.spine, List.length_cons, List.length_append, post.rep.count]
    omega
  have before : t.size = x.prim.keys.card + (ts ∪ (x.rest ∪ f)).keys.card := by
    change t.heap.keys.card = _
    have d := rows_disjoint_union_right.mpr ⟨(rows_disjoint_union_left.mp apart).2, rf⟩
    have e := rows_disjoint_union_right.mp sep
    rw [start, rows_union_card sep, rows_union_card d, rows_union_card pf,
      rows_union_card (rows_disjoint_union_right.mpr ⟨e.1, (rows_disjoint_union_right.mp e.2).2⟩),
      rows_union_card rf]
    omega
  have after : v.size = (primaryRows l).keys.card + pool.keys.card + (ts ∪ (x.rest ∪ f)).keys.card := by
    change v.heap.keys.card = _
    have e := rows_disjoint_union_right.mp sep
    rw [post.posted.heapEq, rows_union_card post.posted.dis, rows_union_card post.posted.separate,
      rows_union_card post.posted.poolDis, rows_union_card post.posted.frame, post.keys,
      rows_union_card (rows_disjoint_union_right.mpr ⟨e.1, (rows_disjoint_union_right.mp e.2).2⟩),
      rows_union_card rf]
    omega
  unfold Image.reserve
  rw [out, bank]
  refine (pay_pool floor run before after pay).trans (Nat.add_le_add_left ?_ _)
  rw [scale, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

end DCH.Unified.Bootstrap.Functor
