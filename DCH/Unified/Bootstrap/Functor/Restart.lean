module

public import DCH.Unified.Bootstrap.Functor.Snapshot
import Mathlib.Tactic

/-! At the doubling boundary the old epoch is swept in full, leaving
the detached enumeration and the stable attached header. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open Reload (cursor)
variable {owned frame : Rows 12} {r a n : ℕ}

def restart (J : PhysJoinDelete M) (S : PhysSecondary hp X) : WideCode J S :=
  let c := cursor (Regs J S) 7
  .seq c ((scanEpoch J S).bank 8)
    (.seq c ((snapshot J S).code c)
      (.seq c ((epochClear12 J S).bank 8)
        (.seq c ((restoreInputs J S).code c) ((startEpoch J S false).bank 8))))

def setupPeak (size len frame j : ℕ) :=
  max (size + len) (1 + (len + frame) + rankCapacity (j+1) + 3)

structure Restarted (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp : ℕ)
    (u : Phase M hp j) (r a : ℕ) (old frame scan : Rows 12) (t : Wide J S) : Prop where
  rows : scan.keys.card = u.data.scan.ret.length
  list : ScanList12 scan (t.reg (cursor _ 1)) u.data.scan.ret
  sep : scan.Disjoint frame
  seed : After J S cp r a old (scan ∪ frame) (initial M hp (j+1)) (seedBalance M S cp (j+1)) t.heap
  node : t.reg (cursor _ 3) = .ptr r
  nil : t.reg (cursor _ 2) = .nil
  head : t.reg (cursor _ 0) = t.reg (cursor _ 1)
  edge : t.reg (cursor _ 5) = .scalar ((2^(j+1) : ℕ) : ℝ)
  hdr : t.reg (cursor _ 6) = .ptr a

set_option maxHeartbeats 500000 in
theorem restart_runs (s : Mem J S) (e : Fin 8 → Word) (heap : s.heap = owned ∪ frame)
    (sep : owned.Disjoint frame) (load : Loaded J S cp u n amount s r a owned)
    (big : 256 ≤ j) :
    ∃ t scan sweep, (restart J S).Runs (s.extend e) t
      (21 * u.data.scan.ret.length + 8 + sweep + startTime (j+1) + 24)
      (setupPeak s.size u.data.scan.ret.length frame.keys.card j) ∧
      Restarted J S cp u r a owned frame scan t ∧
      sweep ≤ clearCost J S * (1 + owned.keys.card) := by
  obtain ⟨v, scan, first, hv, dis, ds, card, list, active, node, hdr, level, edge⟩ :=
    scanEpoch_runs s heap sep load
  obtain ⟨f, save, info⟩ := snapshot_runs v e node hdr level edge
  obtain ⟨w, b, work, clear, hw, db, empty, keep, paid⟩ :=
    epochClear12_runs v hv dis active node
  obtain ⟨y, restore, hy, header, args⟩ := restoreInputs_runs w info
  obtain ⟨z, c, start, hz, dc, ok, kept, _⟩ :=
    startEpoch_runs (j := j+1) cp (big.trans (Nat.le_succ _)) y (hy.trans hw) db (hy.symm ▸ empty) header args
  let k := cursor (Regs J S) 7
  have go := Routine.seq_runs k (Routine.bank_runs _ e first)
    (Routine.seq_runs k save (Routine.seq_runs k (Routine.bank_runs _ f clear)
      (Routine.seq_runs k restore (Routine.bank_runs _ f start))))
  have bv : v.size ≤ s.size + u.data.scan.ret.length := first.output_size
  have bw : w.size ≤ v.size := clear.output_size
  have sz : y.size = 1 + (u.data.scan.ret.length + frame.keys.card) := by
    rw [Store.size, hy, hw, rows_union_card db, rows_union_card ds, card, EmptyAt.keys empty,
      Finset.card_singleton]
  refine ⟨z.extend f, scan, work, go.mono (by omega) ?_, ?_, paid⟩
  · unfold setupPeak
    rw [sz]
    omega
  · have post : After J S cp r a owned (scan ∪ frame) (initial M hp (j+1))
        (seedBalance M S cp (j+1)) z.heap := by
      refine ⟨c, hz, dc, ok, keep.trans kept ?_⟩
      rw [EmptyAt.keys empty]; simp
    have eq (i : Fin 8) := extended_cursor z f i
    exact ⟨card, (eq 1).symm ▸ (info.first.symm ▸ list), ds, post,
      (eq 3).trans info.node, (eq 2).trans info.zero,
      ((eq 0).trans info.ptr).trans ((eq 1).trans info.first).symm,
      (eq 5).trans info.edge, (eq 6).trans info.hdr⟩

end DCH.Unified.Bootstrap.Functor
