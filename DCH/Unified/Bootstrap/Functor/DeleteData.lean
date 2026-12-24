module

public import DCH.Unified.Bootstrap.Functor.InsertData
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
theorem eraseData_runs (J : PhysJoinDelete M) (S : PhysSecondary hp X) (mon : Monotone D)
    (u : Phase M hp j) (p : Point) (big : 256 ≤ j) (live : p ∈ u.data.live) :
    DataUpdate (eraseData J S) (scale J) u (u.erase p big live).ret p
      (updateSpace J S * (1 + u.data.count + 2^j))
      (price M J S * ((j+1) + (D (j^4))^2)) := by
  intro x s amount f ok heap dis bank hx hy
  obtain ⟨start, sep, rf, pf⟩ := ticket_frame ok heap dis
  obtain ⟨t, tk, same, old, book, ptr⟩ :=
    lookupPoint_runs ok s start sep u.data.frame.epoch.capacity live bank hx hy
  obtain ⟨v, ts, pool, l, desk, primary, prim, cost, catalog, vol⟩ :=
    erasePrimary_runs ok big live (same.trans heap) dis book
      (fun k hk => (old.bank k hk).trans (bank k)) ptr
  obtain ⟨w, q, line, stage, poolEq, rows, ledger⟩ :=
    stage_erase ok live old ptr catalog rfl bank
  obtain ⟨z, y, nav, run, done, shadow, pay⟩ := stage.commit (erase_result u p big live)
  have phi := catalog.pool_cost (same.trans start) sep rf pf ok.apart prim
    (erase_charge J (e := (D (j^4))^2) cost)
    (y := y) (done.prim.trans rows) (by rw [done.layout, ledger]) (u.erase p big live).time
  rw [← poolEq] at phi
  obtain ⟨balance, valid, charged⟩ := account_erase mon ok big live done shadow pay phi
  have go := Routine.seq_runs (guard J S) tk (Routine.seq_runs (guard J S) prim
    (Routine.seq_runs (guard J S) line run))
  refine ⟨z, y, balance, _, go.mono le_rfl ?_, done.heap, done.dis, valid, done.bank, done.hdr,
    done.node, charged⟩
  have count := (u.erase_ok p big live mon).1
  exact step_limit stage ok valid heap dis (by omega) (by omega)
    (vol.trans (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))) (Nat.le_add_right ..) tk.output_size (le_max_right _ _) prim.output_size
    (Nat.le_add_right ..) line.output_size

end DCH.Unified.Bootstrap.Functor
