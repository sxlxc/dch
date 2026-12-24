module

public import DCH.Unified.Bootstrap.Functor.Scratch
import Mathlib.Tactic

/-! The journal and its one comparison row are both reclaimed before
returning to the primary. Only the new root and node chain escape. -/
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


open PolyNavZipper FunctorEpoch CostShadow

def replay (S : PhysSecondary hp X) : Program S :=
  .seq (port S 8) (fallback S)
    (.seq (port S 8) (drain S) (Barrier.freeReg (port S 5)))

def replayPeak (a b : RunImage S) (n pool tail lines arcs : ℕ) :=
  max (n + 1) (pool + tail + 1 + (2 * S.spaceC + 9) * b.nf + a.reserve +
    S.spaceC * arcs + lines + S.spaceC + 100)

structure RunArgs (a : RunImage S) (j ticket : ℕ) (desk : EditStore) (s : RunStore S) : Prop where
  first : s.reg (port S 0) = desk.reg 45
  width : s.reg (port S 4) = .scalar (degree j)
  ticketPtr : s.reg (port S 5) = .ptr ticket
  nodes : s.reg (port S 6) = a.l.nodes
  root : s.reg (port S 7) = a.l.root
  nil : s.reg (port S 8) = .nil
  pool : s.reg (port S 9) = desk.reg 5

variable {b : TicketBook} {ts pool tail : Rows 12} {dir : TicketState} {a : RunImage S}
    {lo hi : ℕ → ℕ} {head : Word} {order : List ℕ} {idx : Sentinels.Symbolic.Mutable V}
    {desk : EditStore} {s : RunStore S} {cs : List SCall} {i : ℕ} {p : Point}

set_option maxHeartbeats 500000 in
theorem replay_runs
    (ready : Ready b a ts dir lo hi head order (RecordKeys.Mutable.named b.tag idx))
    (blanks : PolyFleet.RegistryBlanks a.l.c a.owned)
    (journal : Calls12 dir.tkAddr b ts pool desk (cs.map (RecordKeys.Call.named b.tag)))
    (heap : s.heap = a.owned ∪ (pool ∪ tail)) (sep : a.owned.Disjoint (pool ∪ tail))
    (apart : pool.Disjoint tail) (args : RunArgs a j i desk s)
    (point : PointAt12 ts i (RecordKeys.Row.ofPoint b.tag p)) :
    let z := recordRun hp.toVerticalHeap b j idx cs
    let ghost := shadowRun D b j idx cs
    ∃ t d work,
      (replay S).Runs s t (work + 4 * pool.keys.card + 20)
        (replayPeak a d s.size pool.keys.card tail.keys.card (Finset.range b.next).card
          (runArcs (cs.map (RecordKeys.Call.named b.tag)))) ∧
      t.heap = d.owned ∪ tail ∧ d.owned.Disjoint tail ∧
      Ready b d ts dir lo hi head order z.ret.data ∧ PolyFleet.RegistryBlanks d.l.c d.owned ∧
      t.reg (port S 6) = d.l.nodes ∧ t.reg (port S 7) = d.l.root ∧
      t.reg (port S 8) = .nil ∧ ghost.ret.data = costState z.ret.data ∧
      work + d.credit ≤ a.credit + runRate S * ghost.time + runConst S := by
  have onHeap : PointAt12 s.heap i (RecordKeys.Row.ofPoint b.tag p) := by
    obtain ⟨w, rd, fields⟩ := point
    have rd' := ready.nav.ticketsSub i w rd
    exact ⟨w, by rw [heap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd'), rd'], fields⟩
  obtain ⟨v, g, copy, fresh, vst, ptr, keep⟩ := fallback_runs s onHeap args.ticketPtr
  rw [heap] at vst fresh
  let fb := RecordKeys.Row.ofPoint b.tag p
  let row := fallbackRow fb
  obtain ⟨eq, dis, poolDis, gone, size⟩ := append_scratch sep apart fresh row
  let E : RunContext := ⟨b.decode, b.tag, ts, pool ∪ tail.insert g row, Finset.range b.next,
    lo, hi, dir.tkAddr, desk.reg 5, head, order, g, fb, degree j,
    by unfold degree; exact Nat.one_le_pow _ _ (by decide), ⟨rfl, rfl⟩, by
      refine (fallback_point tail g fb).mono ?_
      exact Eq.symm <| Finmap.lookup_union_right (fun h => poolDis g h (Finmap.mem_insert.mpr (.inl rfl)))⟩
  let cur : Cursors := ⟨desk.reg 45, v.reg (port S 1), v.reg (port S 2), v.reg (port S 3)⟩
  have inv : SafeRun E a (RecordKeys.Mutable.named b.tag idx) v cur :=
    ⟨vst.trans eq, dis, SafeNav.protect ready.nav blanks, ready.linked, ready.keys, ready.iso, ready.extra, ready.db,
      ready.bounds, (keep 0 (by decide)).trans args.first, rfl, rfl, rfl,
      (keep 4 (by decide)).trans args.width, ptr, (keep 6 (by decide)).trans args.nodes,
      (keep 7 (by decide)).trans args.root, (keep 8 (by decide)).trans args.nil,
      (keep 9 (by decide)).trans args.pool⟩
  obtain ⟨z, d, work, go, post, shadow, paid⟩ := drain_runs (j := j) inv rfl rfl poolDis
    rfl rfl rfl rfl journal
  obtain ⟨t, free, ht, dt, regs⟩ := scratch_release z post.heap post.dis post.fb gone
  have run := Routine.seq_runs (port S 8) copy (Routine.seq_runs (port S 8) go free)
  refine ⟨t, d, work, run.mono (by omega) ?_, ht, dt,
    ⟨post.nav.forget, post.isolated, post.extra, post.linked, post.keys, post.valid, post.bounds⟩, post.nav.bkt.blanks,
    by rw [regs]; exact post.nodes, by rw [regs]; exact post.root, by rw [regs]; exact post.nil,
    shadow, paid⟩
  rw [max_eq_left go.output_size]
  unfold replayPeak runPeak
  simp only [E, size, le_refl]

end DCH.Unified.Bootstrap.Functor
