module

public import DCH.Unified.Bootstrap.Functor.PrimaryHeap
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


structure CatalogPost (s t : Mem J S) (x : Image S j) (u' : Phase M hp j)
    (dir : TicketState) (ts ts' pool f : Rows 12) (l : Layout j) (desk : EditStore)
    (cs : List SCall) : Prop where
  posted : HandOff t.heap ts' x.rest pool (primaryRows l) f
  sent : Sent s t desk (.ptr l.anchor)
  book : BookAt t ts' u'.book dir
  same : SameTicketFields ts ts'
  keys : ts'.keys = ts.keys
  rep : PrimaryRep12 J u'.data.frame u'.book dir.tkAddr ts' (primaryRows l) x.head l
  shape : RankShape l
  tidy : Tidy l
  order : l.points = u'.data.scan.ret
  last : l.buckets = x.layout.buckets
  journal : Calls12 dir.tkAddr u'.book ts' pool desk (cs.map (RecordKeys.Call.named u'.book.tag))

theorem sent_book {anchor : Word} {b : TicketBook} (h : Sent s t desk anchor)
    (book : BookAt s ts b dir) : BookAt t ts b dir := by
  unfold BookAt
  rw [h.bank 0 (by decide), h.bank 1 (by decide), h.bank 2 (by decide), h.bank 3 (by decide)]
  exact book

theorem addPrimary_runs (iss : Issued J u x p ts dir s) (ok : Valid J cp u x amount)
    (big : 256 ≤ j) (room : u.data.count + 1 ≤ 2 ^ (j + 1)) (fresh : p ∉ u.data.live)
    (heap : s.heap = ts ∪ (x.rest ∪ (x.prim ∪ f)))
    (sep : ts.Disjoint (x.rest ∪ (x.prim ∪ f))) (rf : x.rest.Disjoint f)
    (pf : x.prim.Disjoint f)
    (bank : ∀ k : Fin 16, 4 ≤ k.val → s.reg (saved J S k) = x.bank k) :
    ∃ t ts' pool, ∃ l : Layout j, ∃ desk work,
      (addPrimary J S).Runs s t (2 * AddRegs J + 8 + work) (addLimit J s.size u.data.count) ∧
      work + l.bank J ≤ x.layout.bank J + addRate J * (j+1) ∧
      CatalogPost s t x (u.add p big room fresh).ret dir ts ts' pool f l desk
        (addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh) := by
  obtain ⟨site, loc⟩ := iss.locate ok fresh
  have args := iss.input ok loc heap sep rf pf bank
  obtain ⟨a, part, m, y, v, c, work, final, run, cost, book, same, ins⟩ :=
    iss.add_runs ok loc fresh args (u.data.frame.add p big room fresh)
  obtain ⟨clean, primary, shape, tidy, anchor⟩ := final.primary ok iss loc ins fresh
  obtain ⟨t, go, out, sent⟩ := add_dispatch run
  rw [anchor] at sent
  refine ⟨t, part.markedRows, c, posted m part v clean, ledger J y, work,
    go, cost, out.symm ▸ final.heap ok loc ins clean, sent, sent_book sent book, same,
    (planned_book iss.book part.plan).2, primary, shape, tidy, ?_, rfl, ins.calls⟩
  exact (congrArg (List.cons p) ok.order).trans
    (scan_add (u.data.rebase (u.book.intern_ok p).1) p big room fresh (u.book.intern_ok p).2.1).symm

end DCH.Unified.Bootstrap.Functor
