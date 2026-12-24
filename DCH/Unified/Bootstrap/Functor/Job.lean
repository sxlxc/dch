module

public import DCH.Unified.Bootstrap.Functor.Restore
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

/-- All data needed between the primary update and replay. -/
structure Job (S : PhysSecondary hp X) (j : ℕ) where
  tickets : Rows 12
  dir : TicketState
  layout : Layout j
  desk : EditStore
  pool : Rows 12
  a : RunImage S
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  order : List ℕ

def Job.image (q : Job S j) (s : Mem J S) (d : RunImage S) (rest : Rows 12) : Image S j :=
  ⟨q.tickets, rest, q.dir, s.reg (saved J S 0), s.reg (saved J S 1), s.reg (saved J S 2),
    s.reg (saved J S 3), primaryRows q.layout, q.layout, d.l, d.slot, q.lo, q.hi,
    s.reg (saved J S 8), q.order⟩

structure StageBank (x : Image S j) (l : Layout j) (s t : Mem J S) : Prop where
  hdr : t.reg (header J S) = s.reg (header J S)
  node : t.reg (low J S (rNode 2)) = s.reg (low J S (rNode 2))
  anchor : t.reg (saved J S 5) = .ptr l.anchor
  bank : ∀ k : Fin 16, 4 ≤ k.val → k ≠ 5 → k ≠ 8 → k ≠ 10 → t.reg (saved J S k) = x.bank k

structure Staged (u : Phase M hp j) (s t : Mem J S) (x : Image S j) (u' : Phase M hp j) (p : Point)
    (cs : List SCall) (f : Rows 12) (q : Job S j) : Prop where
  heap : t.heap = q.a.owned ∪ (q.pool ∪ (primaryRows q.layout ∪ f))
  dis : q.a.owned.Disjoint (q.pool ∪ (primaryRows q.layout ∪ f))
  poolDis : q.pool.Disjoint (primaryRows q.layout ∪ f)
  frame : (primaryRows q.layout).Disjoint f
  book : BookAt t q.tickets u'.book q.dir
  six : Six q.tickets q.dir u'.book.next
  rep : PrimaryRep12 J u'.data.frame u'.book q.dir.tkAddr q.tickets (primaryRows q.layout) x.head q.layout
  shape : RankShape q.layout
  tidy : Tidy q.layout
  order : q.layout.points = u'.data.scan.ret
  last : q.layout.buckets = x.layout.buckets
  journal : Calls12 q.dir.tkAddr u'.book q.tickets q.pool q.desk (cs.map (RecordKeys.Call.named u'.book.tag))
  ready : Ready u'.book q.a q.tickets q.dir q.lo q.hi (t.reg (saved J S 8)) q.order
    (RecordKeys.Mutable.named u'.book.tag u.data.idx)
  blanks : RegistryBlanks q.a.l.c q.a.owned
  known : p ∈ u'.book.domain
  args : RunArgs q.a j (q.dir.tkAddr (u'.book.tag p)) q.desk (callStore t (runSrc J S))
  regs : StageBank x q.layout s t
  credit : q.a.credit = x.runImage.credit
  cap : q.a.cap = x.runImage.cap

variable {v w : Mem J S} {q : Job S j}

theorem stage_ports (sent : Sent t v desk (.ptr l.anchor))
    (outside : Apart s t) (keep : LineKeep v w)
    (bank : ∀ k, s.reg (saved J S k) = x.bank k) :
    StageBank x l s w ∧ w.reg (low J S (rX 2)) = desk.reg 45 ∧
      w.reg (low J S (rY 2)) = desk.reg 5 := by
  refine ⟨⟨(keep.low_eq _ (by decide)).trans (sent.hdr.trans (outside.low_eq _ (by decide))),
    (keep.low_eq _ (by decide)).trans (sent.node.trans (outside.low_eq _ (by decide))),
    (keep.bank 5 (by decide) (by decide)).trans sent.anc, ?_⟩,
    (keep.low_eq _ (by decide)).trans sent.first, (keep.low_eq _ (by decide)).trans sent.pool⟩
  intro k hk a b c
  rw [keep.bank k b c, sent.bank k a, outside.bank k hk, bank]

end DCH.Unified.Bootstrap.Functor
