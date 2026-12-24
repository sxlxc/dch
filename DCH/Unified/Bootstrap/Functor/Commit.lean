module

public import DCH.Unified.Bootstrap.Functor.StageErase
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

def Job.peak (q : Job S j) (u' : Phase M hp j) (cs : List SCall) (f : Rows 12)
    (t : Mem J S) (y : Image S j) :=
  replayPeak q.a y.runImage t.size q.pool.keys.card (primaryRows q.layout ∪ f).keys.card
    (Finset.range u'.book.next).card (runArcs (cs.map (RecordKeys.Call.named u'.book.tag)))

structure Committed (s w : Mem J S) (u' : Phase M hp j) (f : Rows 12)
    (q : Job S j) (y : Image S j) : Prop where
  heap : w.heap = y.data ∪ f
  dis : y.data.Disjoint f
  valid : ∀ {v : TaggedPhase M.toMergerSpec (costHeap D) u'.book j}, Mirror u'.data v →
    ∀ cp, Valid J cp u' y (y.balance J cp u' v)
  bank : ∀ k, w.reg (saved J S k) = y.bank k
  hdr : w.reg (header J S) = s.reg (header J S)
  node : w.reg (low J S (rNode 2)) = s.reg (low J S (rNode 2))
  prim : y.prim = primaryRows q.layout
  layout : y.layout = q.layout

theorem Staged.commit (h : Staged u s t x u' p cs f q)
    (result : (recordRun hp.toVerticalHeap u'.book j u.data.idx cs).ret.data =
      RecordKeys.Mutable.named u'.book.tag u'.data.idx) :
    let ghost := shadowRun D u'.book j u.data.idx cs
    ∃ w y work, (runAndCollect J S).Runs t w
      (2 * RunRegs S + 8 + (work + 4 * q.pool.keys.card + 20)) (q.peak u' cs f t y) ∧
      Committed s w u' f q y ∧
      ghost.ret.data = costState (recordRun hp.toVerticalHeap u'.book j u.data.idx cs).ret.data ∧
      work + y.runImage.credit ≤ x.runImage.credit + runRate S * ghost.time + runConst S := by
  obtain ⟨z, d, work, run, out, sep, ready, blanks, nodes, root, nil, shadow, pay⟩ :=
    replay_runs h.ready h.blanks h.journal h.heap h.dis h.poolDis h.args
      (TicketRep12.pointAt12 h.book h.known)
  obtain ⟨w, go, heap, ret⟩ := replay_dispatch run nil
  rw [nodes, root] at ret
  rw [result] at ready
  obtain ⟨rest, split, apart, _⟩ := split_tickets ready.nav.ticketsSub
  let y := q.image t d rest
  have eq : y.runImage = d := by
    change RunImage.mk d.l (q.tickets ∪ rest) d.slot = d
    rw [← split]
  have own : y.owned = d.owned := split.symm
  rw [← eq] at ready
  rw [← own] at out sep blanks
  rw [rows_disjoint_union_right] at sep
  rw [h.credit] at pay
  refine ⟨w, y, work, ?_, ⟨?_, ?_, ?_, h.final_bank ret rest, ret.hdr.trans h.regs.hdr,
    ret.node.trans h.regs.node, rfl, rfl⟩, shadow, ?_⟩
  · unfold Job.peak; rw [eq]; exact go
  · rw [heap, out, Image.data, rows_union_assoc]; rfl
  · exact rows_disjoint_union_left.mpr ⟨sep.2, h.frame⟩
  · intro v mirror cp
    have rep := h.rep
    rw [rep.root] at rep
    exact restore (x := y) h.book rep apart blanks h.six h.shape h.tidy h.order sep.1 ready mirror
  · rw [eq]; exact pay

end DCH.Unified.Bootstrap.Functor
