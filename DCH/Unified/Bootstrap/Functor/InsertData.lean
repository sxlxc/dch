module

public import DCH.Unified.Bootstrap.Functor.Account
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

set_option maxHeartbeats 550000 in
theorem addData_runs (J : PhysJoinDelete M) (S : PhysSecondary hp X) (mon : Monotone D)
    (u : Phase M hp j) (p : Point) (big : 256 ≤ j)
    (room : u.data.count + 1 ≤ 2^(j+1)) (fresh : p ∉ u.data.live) :
    DataUpdate (addData J S) (scale J) u (u.add p big room fresh).ret p
      (updateSpace J S * (1 + u.data.count + 1 + 2^j)) (price M J S * (j+1)) := by
  intro x s amount f ok heap dis bank hx hy
  obtain ⟨start, sep, rf, pf⟩ := ticket_frame ok heap dis
  obtain ⟨t, ts, dir, tk, before, separate, old, issued⟩ :=
    internPoint_runs ok s start sep room bank hx hy
  obtain ⟨v, ts', pool, l, desk, primary, prim, cost, catalog⟩ :=
    addPrimary_runs issued ok big room fresh before separate rf pf
      (fun k hk => (old.bank k hk).trans (bank k))
  obtain ⟨w, q, line, stage, poolEq, rows, ledger⟩ :=
    stage_add ok issued old (rows_disjoint_union_right.mp separate).1 catalog rfl bank
  obtain ⟨z, y, nav, run, done, shadow, pay⟩ :=
    stage.commit (add_result u p big room fresh)
  have phi := catalog.pool_cost before separate rf pf ok.apart prim (add_charge J cost)
    (y := y) (done.prim.trans rows) (by rw [done.layout, ledger]) (u.add p big room fresh).time
  rw [← poolEq] at phi
  obtain ⟨balance, valid, charged⟩ := account_add mon ok big room fresh done shadow pay phi
  have go := Routine.seq_runs (guard J S) tk (Routine.seq_runs (guard J S) prim
    (Routine.seq_runs (guard J S) line run))
  refine ⟨z, y, balance, _, go.mono le_rfl ?_, done.heap, done.dis, valid, done.bank, done.hdr,
    done.node, charged⟩
  have count := (u.add_ok p big room fresh mon).1
  have vol := add_volume ok big room fresh
  exact step_limit stage ok valid heap dis (by omega) (by omega)
    (vol.trans (by omega)) le_rfl tk.output_size (le_max_left _ _) prim.output_size
    le_rfl line.output_size

end DCH.Unified.Bootstrap.Functor
